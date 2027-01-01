import SK1512Translation
import SK1512Past
import SK1509Path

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
variable (θ : ℝ)

def amplitudeAt1512 :=
  if hr : r.length < G then Real.exp (t (site1512 B j ⟨r.length,hr⟩) + θ) else 1

omit [IsGalois ℚ E] in
theorem positiveAt1512 : 0 < amplitudeAt1512 d B t r j θ := by
  unfold amplitudeAt1512
  split <;> positivity

def coveredAt1512 (old : Fin q.p.A → Labels E L) : Array1497 d p₀ r W where
  p := { q.p with
    κ₀ := amplitudeAt1512 d B t r j θ
    pos := positiveAt1512 d B t r j θ
    current := current
    old := old }
  word := q.word
  width := q.width
  top := q.top

omit [IsGalois ℚ E] in
theorem combinedAt1512 (h : translated1512 d B sym current θ)
    (old : Fin q.p.A → Labels E L) (hr : r.length < G)
    (ho : ∀ a, (prior1512 d B sym t p₀ r j q hr a).Perm (list1502 G 1 one_pos (old a)))
    (z : Fin q.p.A × Alphabet d) :
    let v := word1509 d p₀ r q z
    ((initial B (sym ∘ v) (picks1509 d r j) (r.length+1)).map (Erdos366.Phases.shift t)).Perm
      (list1502 G (amplitudeAt1512 d B t r j θ) (positiveAt1512 d B t r j θ) (now1512 d current z.2) ++
       list1502 G 1 one_pos (old z.1)) := by
  intro v
  let a : Fin G := ⟨r.length,hr⟩
  let picks := picks1509 d r j
  have hx : (sym ∘ v) a = sym z.2 := congrArg sym (putHere1509 a (q.word z.1) z.2)
  have hj : picks a = j := newPick1509 d r j a rfl
  have hh := (install1510 B a (sym ∘ v) picks).map (Erdos366.Phases.shift t)
  rw [hx,hj,List.map_append] at hh
  refine hh.trans (List.Perm.append ?_ ?_)
  · have eq : (⟨amplitudeAt1512 d B t r j θ, positiveAt1512 d B t r j θ⟩ : {x : ℝ // 0 < x}) =
        ⟨Real.exp (t (site1512 B j a) + θ), Real.exp_pos _⟩ := by
      apply Subtype.ext
      simp only [amplitudeAt1512,dite_eq_left hr,a]
    have ex := congrArg (fun y : {x : ℝ // 0 < x} =>
      list1502 G y.val y.property (now1512 d current z.2)) eq
    exact (presentAt1512 d B sym t j current θ h a z.2).trans (List.Perm.of_eq ex.symm)
  · have eq : initial B (sym ∘ v) picks a.val =
        initial B (baseline1512 d sym p₀ r q z.1) picks a.val :=
      before1512 d B sym p₀ r j q hr z
    rw [eq]
    exact ho z.1

omit [IsGalois ℚ E] in
theorem markersAt1512 (U : Schedule1497 d p₀ cap G W)
    (hc : 1 ≤ C) (cap₀ : Caps B C) (nd : distinct1511 B)
    (gap : ∀ i j, i < j → t i + 4*(G:ℝ) < t j) (h : translated1512 d B sym current θ) :
    ∃ old : ∀ r j, Fin (U r j).p.A → Labels E L,
      represented1509 d B sym t p₀ (fun r j =>
        coveredAt1512 d B t p₀ r j (U r j) current θ (old r j)) := by
  have h₀ (l : List (Move1493 d G cap)) (i : Fin (G^2)) :=
    preceding1512 d B sym t p₀ l i (U l i) hc cap₀ nd gap
  choose old ho using h₀
  refine ⟨old,?_⟩
  intro l hl i p z
  exact combinedAt1512 d B sym t p₀ l i (U l i) current θ h (old l i) hl (ho l i hl) z

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.amplitudeAt1512
#print axioms Erdos366.Skeleton.Neutral.positiveAt1512
#print axioms Erdos366.Skeleton.Neutral.coveredAt1512
#print axioms Erdos366.Skeleton.Neutral.combinedAt1512
#print axioms Erdos366.Skeleton.Neutral.markersAt1512
