import SK201Sheet
import SK201Inverse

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

/-- Reconstruct each individual coordinate from exactly the rows
on its own band. The proof uses only scale zero. -/
theorem recover201 (j : tapIndex184 d a) {v : FinPlace E} (Z : ScaledModel v 0) :
    HasWindows184 (ι := fun _ => Fin m) (cut184 d a j) Z (carrier184 d a hδ k j)
      (topY184 d t a j) (signalY184 d a j)
      (plain184 d b U a l + wins201 d t a R hδ k) := by
  intro W z hz σ i
  rw [Test.read_add,World.sees_sup] at hz
  have hr := hz.2
  simp only [wins201,Test.read_sum,World.sees_finset_sup,Finset.mem_univ,forall_true_left,
    Test.read_win,Win.sees_read,Win.slope_zero,Band.lid_zero] at hr
  obtain ⟨α,r,c⟩ := j
  have hcoord (h : Option S) (w : Idx n h) :
      Z.RealizesProfile W (.full a.out)
        (((logBand hδ (δ*k (h,σ) i)).scale a.κ₀ a.pos).up 0 (a.floor α+t h))
        (σ • (fun j ω => signalY184 d a (α,r,ShortRows.column n h w) (z j ω))) := by
    let Y : Idx n h → W.Val (fun _ => 𝓞 E) :=
      fun u => σ • (fun j ω => signalY184 d a (α,r,ShortRows.column n h u) (z j ω))
    let A := R h σ i
    exact inverse201 (D := (logBand hδ (δ*k (h,σ) i)).scale a.κ₀ a.pos)
      (t := a.floor α+t h) A.χ A.den A.num A.ne A.eqn Y
      (fun u => (hr.2 (α,r,σ,i,⟨h,u⟩)).2) w
  cases c with
  | inl u => exact hcoord none u
  | inr s => exact hcoord (some s) (0 : Fin 1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover201
