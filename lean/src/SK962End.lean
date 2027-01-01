import SK961End
import SK958End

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


open Real Sensor Profile Finset
variable {D : Type} [Fintype D] {N : ℕ}
variable (l δ : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
  (a T : Fin (N+1) → ℝ) {R r₀ H r B S : ℝ}
set_option maxHeartbeats 7200000
set_option maxRecDepth 36000


def coeff962 (k : Fin (N+1)) (i : D) : ℝ := T k*l k i + δ k i

theorem offset962
    (hr : 0 < R) (h₀ : 0 < r₀) (he : r₀ ≤ r) (hh : 0 ≤ H)
    (ha : ∀ j, 0 ≤ a j) (hm : ∀ k i, h k i ≤ a k.castSucc + B)
    (hB : R * Fintype.card D / r₀ ≤ B)
    (hc : ∀ k, |before961 a H k - a k - T k| ≤ B)
    (hs : ∀ k i, |δ k i| ≤ B*r₀) (j : Fin (N+1)) (i : D) :
    |(target949 l a R r₀ H j i r - lower949 l (coeff962 l δ T) h a R r₀ j i r -
      (T j*l j i + δ j i)/r) - (T j - T j*l j i/r)| ≤ 4*B := by
  obtain ⟨⟨u,v⟩,⟨s,t⟩⟩ := sandwich961 l (coeff962 l δ T) h a hr h₀ he hh ha hm hB j i
  have hb : 0 ≤ B := le_trans (by positivity) hB
  have hd : |δ j i / r| ≤ B := by
    rw [abs_div,abs_of_pos (h₀.trans_le he)]
    exact (div_le_iff₀ (h₀.trans_le he)).mpr ((hs j i).trans (mul_le_mul_of_nonneg_left he hb))
  rw [add_div]
  obtain ⟨l₁,l₂⟩ := abs_le.mp (hc j)
  obtain ⟨d₁,d₂⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith only [hb,u,t,l₁,d₂],by linarith only [hb,v,s,l₂,d₁]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coeff962
#print axioms Erdos366.Skeleton.Neutral.offset962
