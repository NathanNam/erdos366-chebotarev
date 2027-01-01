import SK187Link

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

/-- Only the two ends of a complete run need bounds. The drop on
the basal test may depend on the history and need only hold in mean. -/
theorem halt1493 {I : Type} (v : List I → ℝ) (b : List I → I → ℝ)
    (G : ℕ) (hg : 0 < G) (lo hi e : ℝ) (root : lo ≤ v [])
    (last : ∀ s : List I, s.length = G → v s ≤ hi)
    (basal : ∀ s : List I, s.length < G → ∀ i, v s ≤ b s i + e) :
    ∃ s : List I, s.length < G ∧ ∀ i, v (i::s) ≤ b s i + ((hi-lo)/G + e) := by
  let r := (hi-lo)/(G:ℝ)
  by_contra! bad
  have path (k : ℕ) (hk : k ≤ G) :
      ∃ s : List I, s.length = k ∧ lo + k*r ≤ v s ∧ (0 < k → lo + k*r < v s) := by
    induction k with
    | zero => exact ⟨[],rfl,by simpa using root,by simp⟩
    | succ k ih =>
      obtain ⟨s,hs,h,_⟩ := ih (by omega)
      have hlen : s.length < G := by omega
      obtain ⟨i,hi'⟩ := bad s hlen
      have hb := basal s hlen i
      have hstep : lo + ((k+1:ℕ):ℝ)*r < v (i::s) := by
        rw [Nat.cast_succ]
        change b s i + (r + e) < _ at hi'
        linarith only [hi',hb,h]
      exact ⟨i::s,by simp [hs],hstep.le,fun _ => hstep⟩
  obtain ⟨s,hs,_,h⟩ := path G le_rfl
  have endpt := h hg
  rw [show (G:ℝ)*r = hi-lo by exact mul_div_cancel₀ _ (by positivity)] at endpt
  linarith only [last s hs,endpt]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.halt1493
