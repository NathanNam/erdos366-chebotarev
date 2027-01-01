import SK1399End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Matrix Erdos366.Chain Erdos366.Noise Erdos366.Sim
variable (A : Block1162 T) (v : InfinitePlace K) (σ : K →+* ℂ)

variable {J : Type} [Fintype J] (c : J)
theorem moment1400 {D : Type} [Fintype D] [DecidableEq D] (w : Link Unit D) (f : T.X → D → ℂ) :
    charge746 w (fun x : J → T.X => f (x c)) = charge746 w f := by
  simp only [charge746,← expect1136]
  have he := expect_pi_eval (X:=fun _ : J => T.X) c
    (fun x => (star (f x) ⬝ᵥ w.G *ᵥ f x).re - (f x ⬝ᵥ w.K *ᵥ f x).re)
  exact congrArg (fun y => (y + w.G.trace.re)/2) he

theorem copy1400 (g : Factor) {κ : ℝ} (hk : 0 < κ)
    (hi : Function.Injective (fun i => g.val * (T.band (A.col i)).hi)) :
    feasible918 (fun _ => ()) (fun i => g.val * (T.band (A.col i)).lo)
      (fun i => g.val * (T.band (A.col i)).hi)
      (fun i => A.sector.mass / (g.val * (T.band (A.col i)).lo))
      (fun i => A.sector.mass / (g.val * (T.band (A.col i)).hi))
      (fun (x : J → T.X) i => σ (arg1162 T (A.col i) (x c)) - A.μ v i)
      (price510 T A κ v σ / (κ * g.val)) := by
  obtain ⟨w,he,hl,hL,hU,hx,hc⟩ := fit1399 T A v σ g hk hi
  refine ⟨w,he,hl,hL,hU,hx,?_⟩
  rw [moment1400 T c w (fun y i => σ (arg1162 T (A.col i) y) - A.μ v i)]
  exact hc


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.moment1400
#print axioms Erdos366.Skeleton.Neutral.copy1400
