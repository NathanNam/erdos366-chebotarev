import SK202Scaled
import SK144Mixed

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
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)

/-- The padded row of the pure reading is the primed outer coordinate
minus the same matrix row applied to the primed inner coordinates. -/
theorem outerSignal211 (α : Fin a.A) (r : Fin (batch G)) (i : Padded d)
    (ω : (first d a).Ω) :
    signal (first d a) α r (pureBasis d b.rows (.inl i)) ω =
      primedValue d r (first d a) α (.inl i) ω -
        ∑ c, b.rows i c * signalY184 d a (α,r,c) ω := by
  let M : Matrix (TestIndex d) (Current d) (𝓞 E) :=
    Matrix.of fun _ => pureBasis d b.rows (.inl i)
  have he : signal (first d a) α r (pureBasis d b.rows (.inl i)) ω =
      ∑ c, pureBasis d b.rows (.inl i) c * primedValue d r (first d a) α c ω :=
    signal_primed d M r (b.readAt.symm (.inl i)) (first d a) α ω
  rw [he,Fintype.sum_sum_type]
  simp [pureBasis,sub_eq_add_neg]
  rfl

variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (z : ℝ)
    {W : World Z.series} {x : W.Val (fun _ => (first d a).Ω)}

/-- Project both kinds of exact taps from the same scaled test. -/
theorem plainTaps211 (hx : W.Sees (((plain d b t U a l).scale z).read Z) x) :
    (∀ (α : Fin a.A) (r : Fin (batch G)) (i : Padded d),
      W.HasTapMod (.full a.out) (z*(a.floor α+U)) 0
        (fun j ω => primedValue d r (first d a) α (.inl i) (x j ω) -
          ∑ c, b.rows i c * signalY184 d a (α,r,c) (x j ω))) ∧
    ∀ (α : Fin a.A) (r : Fin (batch G)) (c : Coord n S),
      W.HasTapMod (.full a.out) (z*(a.floor α+t (SlotEnergy.block c))) 0
        (fun j ω => signalY184 d a (α,r,c) (x j ω)) := by
  have ha := hx.assigns
  rw [splitPlain184,map_add,Test.read_add,World.sees_sup] at hx
  constructor
  · have ho := hx.1
    rw [plain184,map_add,Test.read_add,World.sees_sup] at ho
    have h := ho.2
    simp only [outer184,map_sum,Test.tap,Test.scale_run,Test.read_sum,World.sees_finset_sup,
      Test.read_run,Cmd.read,Tap.sees_read,ha,true_and,Finset.mem_univ,forall_true_left] at h
    intro α r i
    exact (h α r i).congr (.of_forall fun j => funext fun ω =>
      outerSignal211 d b a α r i (x j ω))
  · have h := hx.2
    simp only [tapsY184,map_sum,Test.tap,Test.scale_run,Test.read_sum,World.sees_finset_sup,
      Test.read_run,Cmd.read,Tap.sees_read,ha,true_and,Finset.mem_univ,forall_true_left] at h
    exact fun α r c => h (α,r,c)

/-- A cleared integral row on a single block has the common floor tap
without a further loss from the number or size of its coefficients. -/
theorem blockTap211 (hx : W.Sees (((plain d b t U a l).scale z).read Z) x)
    (α : Fin a.A) (r : Fin (batch G)) (h : Option S) (coeffs : Idx n h → 𝓞 E) :
    W.HasTapMod (.full a.out) (z*(a.floor α+t h)) 0 (fun j ω =>
      ∑ c : Idx n h, coeffs c * signalY184 d a (α,r,ShortRows.column n h c) (x j ω)) := by
  refine World.hasTapMod_pointwise_sum (x := fun c j ω =>
    coeffs c * signalY184 d a (α,r,ShortRows.column n h c) (x j ω)) ?_
  intro c _
  have ht := (plainTaps211 d b t U a l Z z hx).2 α r (ShortRows.column n h c)
  cases h <;> exact ht.mul_left (coeffs c)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.outerSignal211
#print axioms Erdos366.Skeleton.Neutral.plainTaps211
#print axioms Erdos366.Skeleton.Neutral.blockTap211
