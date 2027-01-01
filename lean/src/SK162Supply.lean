import OAI.NumberTheory.Beal.JetBounds.LocalJets
import SK162Match
import SK162Read
import SK162Bounds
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
theorem marker_image (hl : z.1 = w.1) (he : frob v.val * z.2.1 = w.2.1)
    (u : (first d a).Ω) :
    frob v.val • (markerWin d a α j k z).x u = (markerWin d a α j k w).x u := by
  rcases z with ⟨l,g,I⟩
  rcases w with ⟨l',g',J⟩
  change l = l' at hl
  change frob v.val * g = g' at he
  subst l' g'
  rfl

/-- Use the current reading on the same projected batch variable.
The arithmetic Frobenius acts on the left of its label. -/
theorem marker_supply (hc : currentBands d a) (hu : v.val.abv (discr E) = 1)
    (hz : z ∈ markerMatches d a p v j w)
    (W : World Z.series) (u : W.Val (fun _ => (first d a).Ω))
    (h : W.Sees (liveMarkers d a p v Z α j) u) :
    Z.RealizesProfile W (markerWin d a α j k w).cut
      (markerProfile (share d z.1) a.κ₀ z.2.2 w.2.2 p)
      (fun n ω => (markerWin d a α j k w).x (u n ω)) := by
  obtain ⟨hnow,hl,he⟩ := marker_match d a p v j z w hz
  obtain ⟨i,hj,hi⟩ := marker_active d a j z hnow
  unfold liveMarkers markerRead at h
  have hx := (World.sees_finset_sup.mp
    ((World.sees_finset_sup.mp h).2 z hnow)).2 k (mem_univ _)
  rw [Win.sees_read,Band.lid_zero] at hx
  have hw := marker_window d a hc i z hi w.2.2 p
  have hm := hx.2.mono (Band.window_up ..).toRadial
    (hw.dilate (Echo.p_pos p)).toRadial (marker_new d a hc i z hi w.2.2 p)
  have hlo := marker_low d a hc i z hi w.2.2 p
  have hp : v.val.resPrime.val = p.val := v.property
  have H := @JetAPI.realizesProfile_frob E _ _ (inferInstance : IsGalois ℚ E) (Jets.jets E) v.val a.κ₀ Z a.pos hu _ hw
    (fun r hr => by rw [hp]; exact hlo r hr) W (markerWin d a α j k z).cut
    (fun n ω => (markerWin d a α j k z).x (u n ω)) (by rw [hp]; exact hm)
  have eq : frob v.val • (fun n ω => (markerWin d a α j k z).x (u n ω)) =
      (fun n ω => (markerWin d a α j k w).x (u n ω)) := by
    funext n ω
    exact marker_image d a p v α j k z w hl he _
  have cut : (markerWin d a α j k z).cut = (markerWin d a α j k w).cut := by
    change Cut.full (a.tag z.1) = Cut.full (a.tag w.1)
    rw [hl]
  rw [eq,cut] at H
  exact H

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker_image
#print axioms Erdos366.Skeleton.Neutral.marker_supply
