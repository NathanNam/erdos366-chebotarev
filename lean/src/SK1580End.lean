import SK1580Cell
import SK1557Data
import SK1529Install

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Global366.GainLink.Packet
set_option maxRecDepth 16000

def position1580 (hp : 0 < G) : slots1557 G → Fin G :=
  Sum.elim (fun i => ⟨i.val,by omega⟩) (fun _ => ⟨G-1,by omega⟩)

theorem inject1580 (hp : 0 < G) : Function.Injective (position1580 hp) := by
  rintro (x|⟨⟩) (y|⟨⟩) e
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin G => z.val) e))
  · have h : x.val = G-1 := congrArg Fin.val e
    omega
  · have h : G-1 = y.val := congrArg Fin.val e
    omega
  · rfl

omit [IsGalois ℚ E] in
theorem letter1580 (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (h : t.length + 1 = G)
    (x : Fin q.p.A × Alphabet d) (l : slots1557 G) :
    word1509Wide d p₀ t q x (position1580 (by omega : 0 < G) l) = col1557 d p₀ t q x l := by
  cases l with
  | inl i =>
    have h₁ : i.val < t.length := by omega
    change put1509 t.length (q.word x.1) x.2 ⟨i.val,by omega⟩ = q.word x.1 i
    simp [put1509,h₁,i.isLt]
  | inr u =>
    have he : t.length = G-1 := by omega
    change put1509 t.length (q.word x.1) x.2 ⟨G-1,by omega⟩ = x.2
    simp [put1509,he]

omit [IsGalois ℚ E] [Fintype L] in
theorem installed1580 {k e : ℕ} (B : Board L E G k e) (s : Signs G k) (j : Picks G) (a : Fin G)
    {z : Bands B} (hz : z = requested1510 B (s a) a (j a) ∨ z = commonFills1510 B a) :
    z ⊆ initial B s j G := by
  have full : ∀ n, a.val+1 ≤ n → n ≤ G → z ⊆ initial B s j n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _ r hr
      apply (install1510 B a s j).mem_iff.mpr
      rcases hz with rfl | rfl
      · exact List.mem_append.mpr (.inl hr)
      · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hr)))
    | succ n _ ih =>
      intro hu r hr
      exact (install1510 B ⟨n,hu⟩ s j).mem_iff.mpr
        (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (ih (by omega) hr)))))
  exact full G a.isLt le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.position1580
#print axioms Erdos366.Skeleton.Neutral.inject1580
#print axioms Erdos366.Skeleton.Neutral.letter1580
#print axioms Erdos366.Skeleton.Neutral.installed1580
