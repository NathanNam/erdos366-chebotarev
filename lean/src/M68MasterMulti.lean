import M68Master

namespace Erdos366.Gate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I J : Sector} {f g h : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Erdos366.Columns Erdos366.Action Erdos366.Cyclic
attribute [local instance] Erdos366.Columns.library_profiles
variable {L m : ℕ} {Ω : World Z.series} {c : Cut}
variable (E : Type) [Field E] [NumberField E]

/-- Coordinate presentation of the tensor master, compatible with focusing. -/
theorem multi_sup (P : BProbe Z.series I (T Z L)) :
    multi Z E P = Finset.univ.sup (fun d : Over.Ix E => P.pull
      (fun j => (Over.proj d : Over E (T Z L j) →+ T Z L j))) := by
  let Q := fun d : Over.Ix E => P.pull
    (fun j => (Over.proj d : Over E (T Z L j) →+ T Z L j))
  change multi Z E P = Finset.univ.sup Q
  refine le_antisymm (BProbe.le_iff.mpr fun W x hx => ?_) (Finset.sup_le fun d _ => ?_)
  · apply (has_multi Z).mpr
    refine ⟨hx.mono (Finset.univ.sup Q).floor,fun i => ?_⟩
    have h : W.Has (Q i).raw x :=
      hx.mono (BProbe.raw_mono (Finset.le_sup (f := Q) (Finset.mem_univ i)))
    exact (BProbe.has_pull.mp h).2
  · apply BProbe.le_iff.mpr
    intro W x hx
    obtain ⟨ht,hy⟩ := (has_multi Z).mp hx
    exact BProbe.has_pull.mpr ⟨ht,hy d⟩

theorem tensor_supplies {P : BProbe Z.series c.J (T Z L)}
    {x : Ω.Val (fun j => Over E (T Z L j))}
    (ht : Ω.Supplies c ⊥ x)
    (hx : ∀ i, Ω.Supplies c P (fun j ω => Over.proj i (x j ω))) :
    Ω.Supplies c (multi Z E P) x := by
  rw [multi_sup,World.supplies_finset_sup ht]
  exact fun i _ => World.supplies_pull.mpr ⟨ht,hx i⟩

end
end Erdos366.Gate
