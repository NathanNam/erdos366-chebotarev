import SK162Supply
import SK162Join
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)
attribute [local instance] Erdos366.Columns.library_profiles

variable (a : Plan d G) (p : Nat.Primes) (v : PPlace E p.val)
  (Z : ScaledModel v.val a.κ₀) (α : Fin a.A) (j : Current d)
  (k : Fin (batch G)) (z w : L × Gal(E/ℚ) × Band)

omit [IsGalois ℚ E] in
theorem marker_full :
    Afford ((markerWin d a α j k z).read Z
      (expanded d z.1 z.2.2 a.κ₀ a.pos G) (markerTop d p) 0) ⊥
        (markerBill d a p a.κ₀ a.pos z) := by
  have h := Win.read_ub_bot Z (markerWin d a α j k z)
    (D := expanded d z.1 z.2.2 a.κ₀ a.pos G) (markerTop_pos d p).le (le_refl 0)
  rw [zero_mul,add_zero,← mul_assoc,mul_comm (markerWin d a α j k z).cut.J.mass] at h
  exact h

/-- One rebate for this occurrence, using the union of all matching
intervals. No equal-length assumption on current or old bands. -/
theorem marker_save (hc : currentBands d a) (hu : v.val.abv (discr E) = 1) :
    Afford ((markerWin d a α j k w).read Z (expanded d w.1 w.2.2 1 one_pos G)
      (markerTop d p) 0) (liveMarkers d a p v Z α j)
      (markerBill d a p 1 one_pos w - markerRebate d a p v j w) := by
  let f := fun z : L × Gal(E/ℚ) × Band =>
    markerProfile (share d z.1) a.κ₀ z.2.2 w.2.2 p
  have hw : ∀ z ∈ markerMatches d a p v j w, Window 0 (f z) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := marker_active d a j z (marker_match d a p v j z w hz).1
    exact marker_window d a hc i z hi _ _
  have hl : ∀ z ∈ markerMatches d a p v j w, ∀ r, 0 < r →
      f z r ≤ (expanded d w.1 w.2.2 1 one_pos G).up 0 (markerTop d p) r := by
    intro z hz
    obtain ⟨hm,he,_⟩ := marker_match d a p v j z w hz
    obtain ⟨i,_,hi⟩ := marker_active d a j z hm
    have h := marker_old d a hc i z hi w.2.2 p
    intro r hr
    exact (h r hr).trans_eq (by rw [he])
  have H := marker_join (markerWin d a α j k w) (expanded d w.1 w.2.2 1 one_pos G)
    (markerTop_pos d p).le (liveMarkers d a p v Z α j) (markerMatches d a p v j w) f
    (fun z _ => marker_nonneg (by unfold share; positivity) a.pos _ _ _) hw hl
    (fun _ h _ h' => marker_unique d a p v j w hc h h')
    (fun z hz => marker_supply d a p v Z α j k z w hc hu hz)
  rw [mul_sub,← mul_assoc,mul_comm (markerWin d a α j k w).cut.J.mass] at H
  rw [markerRebate_eq]
  exact H

omit [IsGalois ℚ E] in
theorem marker_finite (B : Read Z.series (fun _ => (first d a).env))
    (s : ℝ) (hs : 0 < s) (V : Labels E L) (m : L × Gal(E/ℚ) × Band → ℝ)
    (h : ∀ z ∈ V, ∀ k, Afford ((markerWin d a α j k z).read Z
      (expanded d z.1 z.2.2 s hs G) (markerTop d p) 0) B (m z)) :
    Afford (markerRead d a p v Z α j s hs V) B
      (∑ z ∈ V, ∑ _ : Fin (batch G), m z) := by
  unfold markerRead Afford
  rw [map_sum]
  refine (Read.ub_finset_sup (S := fun _ => B) ?_).mono le_rfl
    (Finset.sup_le fun _ _ => le_rfl)
  intro z hz
  exact Afford.sum (c := fun _ => m z) (h z hz)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker_full
#print axioms Erdos366.Skeleton.Neutral.marker_save
#print axioms Erdos366.Skeleton.Neutral.marker_finite
