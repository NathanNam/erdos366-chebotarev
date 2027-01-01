import SK1679History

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 920000
set_option maxRecDepth 25000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem exposure1679 (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (t : List (Move1493Wide d G cap)) (ht : t.length + 1 ≤ G) (j : Fin (G^2)) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d),
      (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
        fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ) +
        ((∑ k : Fin (G-1), if k.val < t.length then activeMass1557 d (q.word x.1 k) else 0) + activeMass1557 d x.2) := by
  intro q x
  have hp : t.length < G := ht
  let w := word1509Wide d p₀ t q x
  let s := letter1518 d ∘ w
  let j₀ := picks1509Wide d t j
  let R := (initial r.B s j₀ (t.length+1)).map (Erdos366.Phases.shift r.t)
  have hrep : R.Perm (list1502 G q.p.κ₀ q.p.pos (now d q.p x.2) ++
      list1502 G 1 one_pos (q.p.old x.1)) := by
    exact r.represented t hp j x
  have columns (l : L) : both268 d q.p x.1 x.2 l = (R.map (mark1547 l)).sum := by
    rw [(hrep.map (mark1547 l)).sum_eq,List.map_append,List.sum_append,
      labels1547,labels1547,both268]
  have single (c : Alphabet d) :
      ((original1511 r.B (letter1518 d c)).map width).sum / (Module.finrank ℚ E:ℝ) =
        activeMass1557 d c := by
    have hmark := (r.translated c).map width
    rw [hmark.sum_eq,← allLeaves1575]
    simp_rw [labels1547]
    exact massActive1575 d q.p (hc q.p rfl) c
  simp_rw [columns]
  rw [allLeaves1575,history1679 r.B s j₀ r.t (t.length+1) ht,add_div,Finset.sum_div]
  apply congrArg (fun v : ℝ => fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ) + v)
  trans ∑ a : Fin G, if a.val < t.length+1 then activeMass1557 d (w a) else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val < t.length+1
    · rw [ite_eq_left ha,ite_eq_left ha]
      exact single (w a)
    rw [ite_eq_right ha,ite_eq_right ha,zero_div]
  exact putSum1679 (G:=G) ⟨t.length,hp⟩ (q.word x.1) x.2 (activeMass1557 d)

omit [IsGalois ℚ E] in
theorem terminal1679 (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (hc : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p)
    (t : List (Move1493Wide d G cap)) (ht : t.length + 1 ≤ G) (j : Fin (G^2)) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let F := baseWidth1514 d pr p₀ G + fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ)
    ∀ (x : Fin q.p.A × Alphabet d),
      residual267 d q.p x.1 x.2 (reserveDepth d p₀ G) +
        (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
          Real.log (scale1557 d p₀ t q F x) := by
  intro q F x
  have h := exposure1679 d sys p₀ pr cap Z C shape current r hc t ht j x
  change (∑ l, both268 d q.p x.1 x.2 l) / (Module.finrank ℚ E:ℝ) =
    fills1679 r.B (t.length+1) / (Module.finrank ℚ E:ℝ) +
      ((∑ k : Fin (G-1), if k.val < t.length then activeMass1557 d (q.word x.1 k) else 0) +
        activeMass1557 d x.2) at h
  rw [logScale1557,zone1547,h]
  simp only [F,add_sub_cancel_left,add_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exposure1679
#print axioms Erdos366.Skeleton.Neutral.terminal1679
