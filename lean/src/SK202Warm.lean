import SK202Hot
import SK202Coeffs
import SK202LocalTap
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
variable (sys : WindowPrice.System E)

/-- For each old place the entire comparison is on the original
changed test. No joint lower bound on its taps is required. -/
theorem warm202 (p : Nat.Primes) (v : PPlace E p.val)
    (η : ℝ) (hR : ∀ h σ i, shortSheet201 d b h σ η (Real.exp δ) (k (h,σ) i) (R h σ i))
    (havoid : ∀ z i, ¬∃ j, ShortRows.resonant d.mesh
      ((Real.exp δ)^(k z i)) (Real.exp δ) p j) :
    (sys.W v.val a.κ₀).cost (plain184 d b U a l + wins201 d t a R hδ k) ≤
      (sys.W v.val a.κ₀).cost (changed d b t U a l p v) := by
  refine (sys.W_transfer v.val a.pos).cost_le fun Z => Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hb,hx⟩ := localTap202 d b t U a l p v Z hz
  rw [Test.read_add,World.sees_sup]
  refine ⟨hb,?_⟩
  have ha := hz.assigns
  simp only [wins201,Test.read_sum,World.sees_finset_sup,Test.read_win,Win.sees_read,
    ha,true_and,Finset.mem_univ,forall_true_left]
  rintro ⟨α,r,σ,i,h,u⟩
  let Y : Idx n h → W.Val (fun _ => 𝓞 E) :=
    fun c j ω => signalY184 d a (α,r,ShortRows.column n h c) (z j ω)
  let j : index201 d a (m := m) := (α,r,σ,i,⟨h,u⟩)
  let w := ShortRows.weight b.family n h p v
  obtain ⟨q,hq,hbound⟩ := coefs202 d b p v h σ _ ((hR h σ i u).2.1 p v) (havoid (h,σ) i)
  have he : Real.exp (δ*k (h,σ) i) = Real.exp δ ^ k (h,σ) i := by
    rw [mul_comm,Real.exp_nat_mul]
  have hlo : (band201 d a hδ k j).lo = a.κ₀ * (Real.exp δ ^ k (h,σ) i) :=
    congrArg (a.κ₀ * ·) he
  have hhi : (band201 d a hδ k j).hi = a.κ₀ * (Real.exp δ * (Real.exp δ ^ k (h,σ) i)) :=
    congrArg (fun s => a.κ₀ * (Real.exp δ * s)) he
  refine hot202 (W := W) (Z := Z) (top := a.floor α + t h)
    (band201 d a hδ k j) a.pos hlo hhi (R h σ i) u σ Y (blockFlag202 d b p v h) w q
    (fun c => ?_) hq hbound
  rw [add_assoc]
  exact hx α r h c

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.warm202
