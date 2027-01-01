import SK1289End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))

def remainder1290 (κ : ℝ) (j : ℕ) :=
  fixed1288 Q pp P₀ U κ j - κ * (∑ s, effective1288 Q s / 2) + κ * extra1289 Q j

theorem tiny1290 (κ : ℝ) : Tendsto (remainder1290 Q pp P₀ U κ) atTop (𝓝 0) := by
  have h := ((costLimit1288 Q pp P₀ U κ).sub
    (tendsto_const_nhds (x:=κ * ∑ s, effective1288 Q s / 2))).add ((small1289 Q).const_mul κ)
  rw [sub_self,mul_zero,zero_add] at h
  exact h

theorem actual1290 (κ ε : ℝ) (τ : K →+* ℂ)
    (R : Rig F (bundle1279 Q pp P₀ U b) (coords1262 Q))
    (hb : 0 < b) (hsize : b^2 ≤ Nat.card (bundle1279 Q pp P₀ U b))
    (V : View Plane (bundle1279 Q pp P₀ U b)) (hV : V.Separates) (site : Ordinary1178 Q → Plane) :
    (κ/b) * (log (Nat.card (bundle1279 Q pp P₀ U b))/2 +
      (allowance1288 Q b + log (Nat.card (raw1172 R b hb hsize V hV site).gears.idx)/2 +
       cost1149 W (data1285 Q pp) b (last999 b) ε τ)) =
      κ * ((∑ s, effective1288 Q s / 2) + leading1289 Q W τ ε) +
        remainder1290 Q pp P₀ U κ b := by
  rw [← add_assoc,mul_add,components1288,
    div_mul_eq_mul_div,mul_div_assoc,charge1289 Q pp b W τ ε hb,remainder1290]
  ring

theorem signal1290 {D : Type} [Field D] (σ : F →+* D)
    (R : Rig F (bundle1279 Q pp P₀ U b) (coords1262 Q)) (hR : R.coeff = array1279 Q pp P₀ U b w e)
    (p : ∀ i, coords1262 Q i → D) (s : Ordinary1178 Q)
    (hs : mode1178 Q s = true → (U s).d = 1 ∧ (U s).cut.J = (U s).cut.I)
    (hx : ∀ z, ((U s).x z:K)/((U s).d:K) = arg1162 (A s.1.1) s.1.2 z)
    (z : bundle1279 Q pp P₀ U b) :
    R.signal σ p s z =
      p s (pick1261 (mode1178 Q s) 0) *
        (σ.comp e) ((U s).x ((pp s.1.1).pr (z.1.1 s.1.1))) +
      p s (pick1261 (mode1178 Q s) 1) * (σ.comp e) ((U s).d : K) *
        (∑ j, σ (word1135 P₀ b w ((z.1.2 s).1 j))) +
      p s (pick1261 (mode1178 Q s) 2) * σ (word1135 P₀ b w ((z.1.2 s).2 0)) := by
  let R₀ : Rig F (orig1270 Q pp P₀ U b) (coords1262 Q) :=
    ⟨Env.atom (U s).cut.I _,View.copy 0 id,R.top,(fun i j x => R.coeff i j (x,z.2)),
      fun _ _ h => h rfl,fun i j x => R.integral i j (x,z.2)⟩
  have h₀ : R₀.coeff = matrix1270 Q pp P₀ U b w e := by
    change (fun i j x => R.coeff i j (x,z.2)) = _
    rw [hR]
    rfl
  exact value1270 Q pp P₀ U b w e σ R₀ h₀ p s hs hx z.1


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remainder1290
#print axioms Erdos366.Skeleton.Neutral.tiny1290
#print axioms Erdos366.Skeleton.Neutral.actual1290
#print axioms Erdos366.Skeleton.Neutral.signal1290
