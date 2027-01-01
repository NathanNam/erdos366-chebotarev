import SK1269End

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

abbrev orig1270 := sample1254 pp × pool1268 Q U (letters996 P₀ b)
abbrev old1270 := other1269 Q pp U (letters996 P₀ b)
def matrix1270 :=
  table1177 P₀ b w (order1269 Q pp U (letters996 P₀ b)) e
    (arg1178 Q (old1270 Q pp P₀ U b)) (final1268 Q pp U (letters996 P₀ b)) (mode1178 Q)
    (denominators1263 Q U) (count1268 Q U) (part1268 Q pp U (letters996 P₀ b))


theorem value1270 {D : Type} [Field D] (σ : F →+* D)
    (R : Rig F (orig1270 Q pp P₀ U b) (coords1262 Q)) (hR : R.coeff = matrix1270 Q pp P₀ U b w e)
    (p : ∀ i, coords1262 Q i → D) (s : Ordinary1178 Q)
    (hs : mode1178 Q s = true → (U s).d = 1 ∧ (U s).cut.J = (U s).cut.I)
    (hx : ∀ z, ((U s).x z:K)/((U s).d:K) = arg1162 (A s.1.1) s.1.2 z)
    (z : orig1270 Q pp P₀ U b) :
    R.signal σ p s z =
      p s (pick1261 (mode1178 Q s) 0) *
        (σ.comp e) ((U s).x ((pp s.1.1).pr (z.1 s.1.1))) +
      p s (pick1261 (mode1178 Q s) 1) * (σ.comp e) ((U s).d : K) *
        (∑ j, σ (word1135 P₀ b w ((z.2 s).1 j))) +
      p s (pick1261 (mode1178 Q s) 2) * σ (word1135 P₀ b w ((z.2 s).2 0)) := by
  let L₀ := letters996 P₀ b
  let d := denominators1263 Q U s
  let x := arg1178 Q (old1270 Q pp P₀ U b) s (order1269 Q pp U L₀ s z).1
  let t := word1135 P₀ b w (order1269 Q pp U L₀ s z).2
  let y := ∑ j, word1135 P₀ b w (part1268 Q pp U L₀ s j z)
  let w₀ := word1135 P₀ b w (final1268 Q pp U L₀ s z)
  have hm : mode1178 Q s = true → e d = 1 ∧ y = t := by
    intro hm
    exact ⟨by simp [d,denominators1263,(hs hm).1],
      active1268 Q pp U L₀ (word1135 P₀ b w) s (hs hm).2 z⟩
  have ha := sum1266 σ (mode1178 Q s) (p s) (e d) (e x) y t w₀ hm
  have h₁ : d*x = ((U s).x ((pp s.1.1).pr (z.1 s.1.1)) : K) := by
    unfold x
    rw [source1269]
    exact cleared1268 Q pp U L₀ s hx z
  have h₂ : y = ∑ j, word1135 P₀ b w ((z.2 s).1 j) :=
    sum1268 Q pp U L₀ (word1135 P₀ b w) s z
  rw [Rig.signal,hR]
  rw [← map_sum,← h₂,← h₁]
  simpa only [matrix1270,table1177,coeff1158,d,x,y,t,w₀,old1270,L₀,final1268,
    RingHom.comp_apply,Function.comp_apply,denominators1263,map_mul] using! ha

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orig1270
#print axioms Erdos366.Skeleton.Neutral.old1270
#print axioms Erdos366.Skeleton.Neutral.matrix1270
#print axioms Erdos366.Skeleton.Neutral.value1270
