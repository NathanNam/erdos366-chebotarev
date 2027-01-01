import SK964End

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


open Real Sensor Profile Finset Asymptotic
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) [Bose]
variable {D : Type} [Fintype D] {N : ℕ}
variable (l δ : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
  (a T : Fin (N+1) → ℝ) {R r₀ H r B S : ℝ}
set_option maxHeartbeats 7200000
set_option maxRecDepth 36000


theorem sum965
    (hr : 0 < R) (h₀ : 0 < r₀) (hh : 0 ≤ H)
    (ha : ∀ j, 0 ≤ a j) (hm : ∀ k i, h k i ≤ a k.castSucc + B)
    (hB : R * Fintype.card D / r₀ ≤ B)
    (hc : ∀ k, |before961 a H k - a k - T k| ≤ B)
    (hs : ∀ k i, |δ k i| ≤ B*r₀)
    (hR : R ≤ B*r₀) (hS : 2*(4*B) < S) (hT : ∀ k, S ≤ T k)
    (hstep : ∀ k : Fin N, T k.succ = S)
    (horder : ∀ i, StrictMono fun k => l k i)
    (hl : ∀ k i, r₀ ≤ l k i) (hw : ∀ k i, 0 ≤ coeff962 l δ T k i) :
    (∑ k, fee945 L (Cut.full I) (lower949 l (coeff962 l δ T) h a R r₀ k)
      (target949 l a R r₀ H k) (coeff962 l δ T k)) -
      (∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  have hg := Finset.sum_le_sum (s:=univ) fun i _ =>
    column964 L I l δ h a T hr h₀ hh ha hm hB hc hs hR hS hT hstep horder hl hw i
  rw [sum_sub_distrib,← map_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hg
  unfold fee945 at hg ⊢
  rw [sum_comm] at hg
  conv_rhs => rw [sum_comm]
  exact hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sum965
