import SK202Emit
import SK201Cover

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

/-- One resonant row at one place in the original apparatus.
The scale multiplies tops, leaving the band and the positive
laboratory scale fixed. -/
def oneRead202 (v : FinPlace E) (z : ℝ) (j : index201 d a (m := m)) : Prop :=
  ∀ Z : ScaledModel v a.κ₀,
    (Test.win (rowWin201 d a R j) (band201 d a hδ k j) (z * top201 d t a j)).read Z ≤
      ((plain d b t U a l).scale z).read Z

/-- Off a resonance the third part of localRows is enough. -/
theorem integral202 (hb : inputs d b) (η : ℝ)
    (hR : ∀ h σ i, shortSheet201 d b h σ η (Real.exp δ) (k (h,σ) i) (R h σ i))
    (v : FinPlace E) (hv : v ∈ extra201 d b a k (Real.exp δ)) (z : ℝ)
    (j : index201 d a (m := m))
    (hoff : ¬∃ m, ShortRows.resonant d.mesh
      ((Real.exp δ) ^ k (j.2.2.2.2.1,j.2.2.1) j.2.2.2.1)
      (Real.exp δ) v.resPrime m) :
    oneRead202 d b t U a l R hδ k v z j := by
  obtain ⟨α,r,σ,i,h,u⟩ := j
  let y : PPlace E v.resPrime.val := ⟨v,rfl⟩
  have ho : v.resPrime ∉ b.pr := fun hp => (Finset.mem_sdiff.mp hv).2
    (Finset.mem_biUnion.mpr ⟨v.resPrime,Finset.mem_union_left _ hp,
      Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩)
  have hw := (hb.2.2.2.2.2.2 v.resPrime ho y).1
  have hint := ((hR h σ i u).2.1 v.resPrime y).2.2
    (fun _ => by simp [ShortRows.weight,hw]) hoff
  intro Z
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [splitPlain184,map_add,Test.read_add,World.sees_sup] at hx
  have hy := hx.2
  simp only [tapsY184,map_sum,Test.tap,Test.scale_run,Test.read_sum,World.sees_finset_sup,
    Test.read_run,Cmd.read,Tap.sees_read,ha,true_and,Finset.mem_univ,forall_true_left] at hy
  let X : Idx n h → W.Val (fun _ => 𝓞 E) :=
    fun c j ω => signalY184 d a (α,r,ShortRows.column n h c) (x j ω)
  have hs (c : Idx n h) : W.HasTapMod (.full a.out) (z*(a.floor α + t h)) 0 (X c) := by
    have hc := hy (α,r,ShortRows.column n h c)
    cases h <;> exact hc
  rw [Test.read_win,Win.sees_read]
  exact ⟨ha,emit202 (Z := Z) (W := W) (band201 d a hδ k (α,r,σ,i,⟨h,u⟩))
    le_rfl (R h σ i) u σ X hs (Or.inr hint)⟩

theorem scaled202 (hb : inputs d b) (η : ℝ)
    (hR : ∀ h σ i, shortSheet201 d b h σ η (Real.exp δ) (k (h,σ) i) (R h σ i))
    (v : FinPlace E) (hv : v ∈ extra201 d b a k (Real.exp δ)) (z : ℝ)
    (hone : ∀ j : index201 d a (m := m), (∃ q, ShortRows.resonant d.mesh
      ((Real.exp δ) ^ k (j.2.2.2.2.1,j.2.2.1) j.2.2.2.1) (Real.exp δ) v.resPrime q) →
      oneRead202 d b t U a l R hδ k v z j) (Z : ScaledModel v a.κ₀) :
    ((wins201 d t a R hδ k).scale z).read Z ≤ ((plain d b t U a l).scale z).read Z := by
  simp only [wins201,map_sum,Test.win,Test.scale_run,Test.read_sum]
  refine Finset.sup_le fun j _ => ?_
  by_cases hr : ∃ q, ShortRows.resonant d.mesh
    ((Real.exp δ) ^ k (j.2.2.2.2.1,j.2.2.1) j.2.2.2.1) (Real.exp δ) v.resPrime q
  · exact hone j hr Z
  exact integral202 d b t U a l R hδ k hb η hR v hv z j hr Z

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oneRead202
#print axioms Erdos366.Skeleton.Neutral.integral202
#print axioms Erdos366.Skeleton.Neutral.scaled202
