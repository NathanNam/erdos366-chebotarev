import SK211HJet

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile

omit [IsGalois ℚ E] in
theorem inverse1555 {p : ℕ} (hp : p.Prime) (D : 𝓞 E)
    (hu : ∀ v : PPlace E p, v.val.abv (D:E) = 1) (r : ℕ) :
    ∃ m : 𝓞 E, modO (p^r) (m * D) = 1 := by
  have hc : IsCoprime D (p : 𝓞 E) := by
    rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
    by_contra hn
    obtain ⟨m,hm,h⟩ := Ideal.exists_le_maximal _ hn
    have hd : D ∈ m := (sup_le_iff.mp h).1 (Ideal.mem_span_singleton_self D)
    have hpm : (p : 𝓞 E) ∈ m := (sup_le_iff.mp h).2 (Ideal.mem_span_singleton_self _)
    have hmb : m ≠ ⊥ := fun he => (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 E) ≠ 0)
      (Ideal.mem_bot.mp (he ▸ hpm))
    let v : FinPlace E := ⟨m,hm.isPrime,hmb⟩
    have hv := (v.prime_mem_iff p hp).mp hpm
    exact (v.abv_eq_one_iff D).mp (hu ⟨v,hv⟩) hd
  have ht : IsCoprime D ((p^r : ℕ) : 𝓞 E) := by
    rw [Nat.cast_pow]
    exact hc.pow_right
  obtain ⟨m,n,he⟩ := ht
  refine ⟨m,?_⟩
  have hh := congrArg (modO (p^r)) he
  rw [map_add, map_mul _ n _, map_natCast, ModO.cast_self, mul_zero, add_zero, map_one] at hh
  exact hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inverse1555
