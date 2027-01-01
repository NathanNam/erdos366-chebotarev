import SK185Box
import BP78Survive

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

/-- All conjugates are units at every place above p when the
archimedean bound makes the nonzero integer norm smaller than p.
No residue-degree or splitting assumption is required. -/
theorem safe185 {X : ℝ} (_hx : 0 < X) {p : ℕ} (hp : p.Prime)
    (hbig : X ^ (Module.finrank ℚ E) < (p:ℝ)) {z : E} (hz : box185 X z) :
    safe p z := by
  by_cases h : z = 0
  · exact Or.inl h
  right
  intro v g
  let a : 𝓞 E := ⟨z,hz.1⟩
  have ha : a ≠ 0 := fun he => h (congrArg (fun w : 𝓞 E => (w:E)) he)
  have hnorm := Erdos366.CollisionGate.bound_norm a X
    (fun σ => hz.2 (RingHom.equivRatAlgHom E ℂ σ))
  rw [NumberField.Embeddings.card] at hnorm
  have hs : (Algebra.norm ℤ a).natAbs < p := by exact_mod_cast hnorm.trans_lt hbig
  let w := v.val.comap g.toRingHom
  have hw : w.resPrime.val = p := by
    rw [show w = v.val.comap g.toRingHom from rfl,FinPlace.resPrime_comap]
    exact v.property
  change v.val.abv (g.toRingHom (a : E)) = 1
  rw [← FinPlace.abv_comap]
  apply (w.abv_eq_one_iff a).mpr
  intro hm
  have hd := Ideal.absNorm_dvd_norm_of_mem hm
  rw [w.absNorm_eq,hw,← Int.dvd_natAbs,Int.natCast_dvd_natCast] at hd
  have hlow : p ≤ p ^ w.f :=
    Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ w.f_pos.ne')
  exact hs.not_ge (hlow.trans (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr ha)) hd))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.safe185
