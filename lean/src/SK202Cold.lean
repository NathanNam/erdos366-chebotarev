import SK202Emit
import SK201Sheet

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

open Profile Spectral

/-- At zero scale, a test on an arbitrary short basis is supplied
by the original coordinate taps when the modified tops fit. -/
theorem tapCost202 (sys : WindowPrice.System E) (H : index201 d a (m := m) → ℝ)
    (ht : ∀ j, H j ≤ a.floor j.1 + t j.2.2.2.2.1) :
    sys.C.cost (plain184 d b U a l + ∑ j, Test.win (rowWin201 d a R j)
      (band201 d a hδ k j) (H j)) ≤ sys.C.cost (plain d b t U a l) := by
  rw [splitPlain184]
  refine sys.C_transfer.cost_le fun Z => ?_
  rw [Test.read_add,Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W z hz => ?_)
  have ha := hz.assigns
  simp only [tapsY184,Test.read_sum,World.sees_finset_sup,Test.read_tap,
    Tap.sees_read,ha,true_and,Finset.mem_univ,forall_true_left] at hz
  simp only [Test.read_sum,World.sees_finset_sup,Test.read_win,Win.sees_read,
    ha,true_and,Finset.mem_univ,forall_true_left]
  rintro ⟨α,r,σ,i,h,u⟩
  let Y : Idx n h → W.Val (fun _ => 𝓞 E) :=
    fun c j ω => signalY184 d a (α,r,ShortRows.column n h c) (z j ω)
  let j : index201 d a (m := m) := (α,r,σ,i,⟨h,u⟩)
  have hs (c : Idx n h) : W.HasTapMod (.full a.out) (a.floor α + t h) 0 (Y c) := by
    have hc := hz (α,r,ShortRows.column n h c)
    cases h <;> exact hc
  exact emit202 (Z := Z) (W := W) (band201 d a hδ k j) (ht j) (R h σ i)
    u σ Y hs (Or.inl rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tapCost202
