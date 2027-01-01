import SK1511End
import SK1509Aligned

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 3900000
set_option maxRecDepth 13500

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
  (t : Fin (lengthOf B) → ℝ) (p₀ : ℕ → ℕ) {cap W C : ℝ}
  (r : List (Move1493 d G cap)) (j : Fin (G^2)) (q : Array1497 d p₀ r W)
  (current : ↥d.positiveMass → Labels E L)

def baseline1512 (a : Fin q.p.A) : Signs G k :=
  put1509 r.length (sym ∘ q.word a) 0

omit [IsGalois ℚ E] in
theorem before1512 (hr : r.length < G) (z : Fin q.p.A × Alphabet d) :
    initial B (sym ∘ word1509 d p₀ r q z) (picks1509 d r j) r.length =
      initial B (baseline1512 d sym p₀ r q z.1) (picks1509 d r j) r.length := by
  apply prefix_lists
  intro i hi
  refine ⟨?_,Or.inr rfl⟩
  have hm : i.val < G-1 := by omega
  simp only [Function.comp_apply,word1509,baseline1512,put1509,hi,ite_true,dite_eq_left hm]

def prior1512 (hr : r.length < G) (a : Fin q.p.A) :=
  (oldRaw1511 B ⟨r.length,hr⟩ (baseline1512 d sym p₀ r q a) (picks1509 d r j)).map
    (Erdos366.Phases.shift t)

omit [IsGalois ℚ E] in
theorem preceding1512 (hc : 1 ≤ C) (cap₀ : Caps B C) (nd : distinct1511 B)
    (gap : ∀ i j, i < j → t i + 4*(G:ℝ) < t j) :
    ∃ old : Fin q.p.A → Labels E L,
      ∀ (hr : r.length < G) (a : Fin q.p.A),
        (prior1512 d B sym t p₀ r j q hr a).Perm (list1502 G 1 one_pos (old a)) := by
  by_cases hr : r.length < G
  · have h (a : Fin q.p.A) := oldLabels1511 B ⟨r.length,hr⟩
      (baseline1512 d sym p₀ r q a) (picks1509 d r j) t hc cap₀ nd gap
    choose f hf using h
    exact ⟨f,fun _ => hf⟩
  · exact ⟨fun _ => ∅,fun h => (hr h).elim⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.baseline1512
#print axioms Erdos366.Skeleton.Neutral.before1512
#print axioms Erdos366.Skeleton.Neutral.prior1512
#print axioms Erdos366.Skeleton.Neutral.preceding1512
