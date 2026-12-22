import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

def wishpool_target_prop : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = 2 ^ p - 1 →
      ∀ x y : G, x * y = y * x

/-!
Prime divisors of automorphism groups of order-q and order-q² groups.

The reverse-direction examples for the same problem are due to @chronoai-shining
https://github.com/lean4human/L4H-20261220-004448-84E2-AbelianGroupsOfMersenneOrder/issues/2#issuecomment-7878091716

The forward restriction below uses Mathlib's Cauchy theorem
(`exists_prime_orderOf_dvd_card'`), fixed-point congruence
(`IsPGroup.card_modEq_card_fixedPoints`) and Lagrange theorem
(`Subgroup.card_subgroup_dvd_card`).
-/

namespace AbelianOrder

theorem aut_prime {H : Type} [Group H] [Finite H] {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (ne : r ≠ q)
    (hc : Nat.card H = q ∨ Nat.card H = q ^ 2)
    (hd : r ∣ Nat.card (MulAut H)) :
    r ∣ q - 1 ∨ (Nat.card H = q ^ 2 ∧ r ∣ q + 1) := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := MulAut H) r hd
  let P := Subgroup.zpowers σ
  have hP : IsPGroup r P :=
    IsPGroup.of_card (((Nat.card_zpowers σ).trans hσ).trans (pow_one r).symm)
  let F : Subgroup H :=
    { carrier := {x | ∀ g : P, (g : MulAut H) x = x}
      one_mem' := fun g => map_one (g : MulAut H)
      mul_mem' := by
        intro x y hx hy g
        exact (map_mul (g : MulAut H) x y).trans (congrArg₂ (· * ·) (hx g) (hy g))
      inv_mem' := by
        intro x hx g
        exact (map_inv (g : MulAut H) x).trans (congrArg Inv.inv (hx g)) }
  have hdiff : r ∣ Nat.card H - Nat.card F :=
    (hP.card_modEq_card_fixedPoints H).symm.dvd'
  have hproper : Nat.card F ≠ Nat.card H := by
    intro heq
    have htop : F = ⊤ := F.eq_top_of_card_eq heq
    have he : σ = 1 := by
      apply MulEquiv.ext
      intro x
      have hx : x ∈ F := by rw [htop]; exact Subgroup.mem_top x
      change ∀ g : P, (g : MulAut H) x = x at hx
      exact hx ⟨σ, Subgroup.mem_zpowers σ⟩
    exact hr.ne_one (hσ.symm.trans (orderOf_eq_one_iff.mpr he))
  have hdiv : Nat.card F ∣ q := by
    rcases hc with h | h
    · exact F.card_subgroup_dvd_card.trans h.dvd
    · by_contra hn
      have he : Nat.card F = q ^ (1 + 1) :=
        Nat.eq_prime_pow_of_dvd_least_prime_pow (k := 1) hq
          (by rwa [pow_one]) (F.card_subgroup_dvd_card.trans h.dvd)
      exact hproper (he.trans h.symm)
  rcases (Nat.dvd_prime hq).mp hdiv with hf | hf
  · rw [hf] at hdiff
    rcases hc with h | h
    · exact Or.inl (by rwa [h] at hdiff)
    · have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        simpa only [one_pow] using Nat.sq_sub_sq q 1
      rw [h, hfac] at hdiff
      exact (hr.dvd_mul.mp hdiff).elim (fun hp => Or.inr ⟨h, hp⟩) Or.inl
  · rcases hc with h | h
    · exact (hproper (hf.trans h.symm)).elim
    · have hfac : q ^ 2 - q = q * (q - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, pow_two]
      rw [h, hf, hfac] at hdiff
      exact Or.inl ((hr.dvd_mul.mp hdiff).resolve_left
        (fun hp => ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp hp)))

end AbelianOrder

/-! The converse to the three constructions in the discussion of Dattier's
question, in the form of an implication valid for every finite group.
The normalizer calculation follows Mathlib.GroupTheory.Transfer,
IsCyclic.normalizer_le_centralizer. Instead of assuming that the Sylow prime
is the least prime, we use the fixed subgroup of a prime-order automorphism.

https://github.com/lean4human/L4H-20261220-004448-84E2-AbelianGroupsOfMersenneOrder/issues/2
-/
namespace AbelianOrder

open Subgroup

def Obstruction (n : ℕ) : Prop :=
  (∃ q : ℕ, q.Prime ∧ q^3 ∣ n) ∨
  (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ r ∣ q-1 ∧ q*r ∣ n) ∨
  (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ r ∣ q+1 ∧ q^2*r ∣ n)

variable {G : Type} [Group G] [Finite G] {q : ℕ} [Fact q.Prime]

theorem sylow_size (P : Sylow q G) (hd : q ∣ Nat.card G)
    (no : ¬ Obstruction (Nat.card G)) : Nat.card P = q ∨ Nat.card P = q^2 := by
  have prime : q.Prime := Fact.out
  have div : q ∣ Nat.card P := by
    rw [← P.index_mul_card] at hd
    exact (prime.dvd_mul.mp hd).resolve_left P.not_dvd_index
  obtain ⟨k,hk⟩ := P.2.exists_card_eq
  have lo : k ≠ 0 := by
    intro h
    rw [hk, h, pow_zero] at div
    exact prime.not_dvd_one div
  have hi : k < 3 := by
    by_contra! h
    apply no
    refine .inl ⟨q, prime, dvd_trans ?_ (card_subgroup_dvd_card (P : Subgroup G))⟩
    rw [hk]
    exact pow_dvd_pow q h
  rcases show k = 1 ∨ k = 2 by omega with h | h
  · left
    simpa only [h, pow_one] using hk
  · right
    simpa only [h] using hk

omit [Finite G] in
private theorem small_comm (P : Sylow q G) (size : Nat.card P = q ∨ Nat.card P = q^2) :
    IsMulCommutative P := by
  rcases size with h | h
  · let _ := isCyclic_of_prime_card h
    infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq h

theorem central (P : Sylow q G) (hd : q ∣ Nat.card G)
    (no : ¬ Obstruction (Nat.card G)) : normalizer P ≤ centralizer (P : Set G) := by
  have prime : q.Prime := Fact.out
  have size := sylow_size P hd no
  let : IsMulCommutative P := small_comm P size
  have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex] at key
  apply relIndex_eq_one.mp
  by_contra hn
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd hn
  have rn : r ∣ Nat.card G :=
    (dr.trans (relIndex_dvd_card ..)).trans (card_subgroup_dvd_card _)
  have ne : r ≠ q := by
    intro e
    subst r
    exact P.not_dvd_index ((dr.trans (relIndex_dvd_of_le_left _ P.le_centralizer)).trans
      (relIndex_dvd_index_of_le P.le_normalizer))
  have cop := (Nat.coprime_primes prime hr).mpr ne.symm
  apply no
  rcases aut_prime prime hr ne size (dr.trans key) with h | ⟨h2,h⟩
  · exact .inr (.inl ⟨q,r,prime,hr,h,cop.mul_dvd_of_dvd_of_dvd hd rn⟩)
  · have dq : q^2 ∣ Nat.card G := h2 ▸ card_subgroup_dvd_card (P : Subgroup G)
    exact .inr (.inr ⟨q,r,prime,hr,h,(cop.pow_left 2).mul_dvd_of_dvd_of_dvd dq rn⟩)

theorem commute (no : ¬ Obstruction (Nat.card G)) (x y : G) : x*y = y*x := by
  by_contra diff
  let z := x*y*(y*x)⁻¹
  have nz : orderOf z ≠ 1 := fun h => diff (mul_inv_eq_one.mp (orderOf_eq_one_iff.mp h))
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd nz
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  have hd := dp.trans (orderOf_dvd_natCard z)
  have hc := central P hd no
  have c := small_comm P (sylow_size P hd no)
  let f := MonoidHom.transferSylow P hc
  have hz : z ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    simp only [z, map_mul, map_inv, mul_inv_eq_one]
    exact c.is_comm.comm _ _
  exact MonoidHom.not_dvd_card_ker_transferSylow P hc
    (dp.trans (f.ker.orderOf_dvd_natCard hz))

theorem sufficient (no : ∀ p : ℕ, p.Prime → ¬ Obstruction (2^p-1)) :
    wishpool_target_prop := by
  intro p hp G _ _ card x y
  exact commute (card.symm ▸ no p hp) x y

end AbelianOrder

#print axioms AbelianOrder.commute
#print axioms AbelianOrder.sufficient
