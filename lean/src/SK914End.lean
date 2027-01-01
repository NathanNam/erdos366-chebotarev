import SK912End
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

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


open Finset Sensor WindowPrice
variable {D : Type} [Fintype D] {n : ℕ} (I : D → Band) (g : Factor)
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000


open Real

def zeroCost914 (p q : ℝ) :=
  ((1-eulerMascheroniConstant)*(p-q)+p*log p-q*log q-(p-q)*log (p-q))/2

theorem vanish914 {p q : ℝ → ℝ} {a : ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 a)) (hq : Tendsto q (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => zeroCost914 (p t) (q t)) (𝓝[>] 0) (𝓝 0) := by
  have h (u : ℝ → ℝ) (r : ℝ) (hu : Tendsto u (𝓝[>] 0) (𝓝 r)) :
      Tendsto (fun t => u t * log (u t)) (𝓝[>] 0) (𝓝 (r*log r)) :=
    (Real.continuous_mul_log.tendsto r).comp hu
  have hv := (((((hp.sub hq).const_mul (1-eulerMascheroniConstant)).add
    (h p a hp)).sub (h q a hq)).sub (h _ _ (hp.sub hq))).div_const 2
  simpa only [sub_self,mul_zero,zero_add,zero_mul,sub_zero,zero_div] using! hv

def extras914 (n : ℕ) (ω : D → ℝ) (t : ℝ) :=
  ∑ c : Column911 D n, ∑ k : Fin (n+1),
    if c.2.val c.1 < n-k.val then
      zeroCost914 (ω c.1 / edge912 I g t c k.val) (ω c.1 / edge912 I g t c (k.val+1))
    else 0

theorem total914 (n : ℕ) (ω : D → ℝ) :
    Tendsto (extras914 I g n ω) (𝓝[>] 0) (𝓝 0) := by
  have he (c : Column911 D n) (k : Fin (n+1)) : Tendsto (fun t =>
      if c.2.val c.1 < n-k.val then
        zeroCost914 (ω c.1 / edge912 I g t c k.val) (ω c.1 / edge912 I g t c (k.val+1))
      else 0) (𝓝[>] 0) (𝓝 0) := by
    by_cases h : c.2.val c.1 < n-k.val
    · simp only [ite_eq_left h]
      have ht (j : ℕ) : Tendsto (fun t => ω c.1 / edge912 I g t c j)
          (𝓝[>] 0) (𝓝 (ω c.1 / edge912 I g 0 c j)) :=
        tendsto_const_nhds.div (continuity912 I g c j) (pos912 I g le_rfl c j).ne'
      have h₁ := ht k.val
      rw [(early912 I g one_pos c k.val h).2] at h₁
      exact vanish914 h₁ (ht (k.val+1))
    simp only [ite_eq_right h]
    exact tendsto_const_nhds
  simpa only [sum_const_zero] using!
    tendsto_finsetSum univ fun c _ => tendsto_finsetSum univ fun k _ => he c k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zeroCost914
#print axioms Erdos366.Skeleton.Neutral.vanish914
#print axioms Erdos366.Skeleton.Neutral.extras914
#print axioms Erdos366.Skeleton.Neutral.total914
