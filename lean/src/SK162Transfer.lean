import SK162Cost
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

/-- Pay for the current markers in full and charge every old marker
relative to exactly the same current family in its column. -/
theorem marker_read_column (hc : currentBands d a) (hu : v.val.abv (discr E) = 1) :
    Afford (liveMarkers d a p v Z α j ⊔ priorMarkers d a p v Z α j) ⊥
      ((∑ z ∈ now d a (onX d j), ∑ _k : Fin (batch G), markerBill d a p a.κ₀ a.pos z) +
       (∑ w ∈ a.old α, ∑ _k : Fin (batch G),
         (markerBill d a p 1 one_pos w - markerRebate d a p v j w))) := by
  rw [sup_comm,add_comm (_ : ℝ)]
  have ho := marker_finite d a p v Z α j (liveMarkers d a p v Z α j) 1 one_pos (a.old α)
    (fun w => markerBill d a p 1 one_pos w - markerRebate d a p v j w)
    (fun w _ k => marker_save d a p v Z α j k w hc hu)
  have hn := marker_finite d a p v Z α j ⊥ a.κ₀ a.pos (now d a (onX d j))
    (markerBill d a p a.κ₀ a.pos) (fun z _ k => marker_full d a p v Z α j k z)
  exact ho.attach.trans hn

theorem marker_total_ub (hG : 0 < G) (hc : currentBands d a) (hu : v.val.abv (discr E) = 1) :
    Afford (((first d a).markers.scale (markerTop d p / (G:ℝ)^300)).read Z) ⊥
      (markerTotal d a p v) := by
  rw [allMarkers_read d a p v Z hG]
  unfold markerTotal
  exact Afford.sum fun α => Afford.sum fun j => marker_read_column d a p v Z α j hc hu

omit [IsGalois ℚ E] in
theorem marker_prefix_zero (pr : Finset Nat.Primes) (l : ℕ) :
    ((prefixes (first d a) pr l).scale 0).read Z = ⊥ := by
  apply Test.read_scale_zero_of
  simp only [prefixes,Test.all_sum,Test.all_tap,implies_true]

/-- The reduced prior reads the same scaled background on both sides.
The zero-height prefix contributes no reading even at positive scale. -/
theorem marker_cost (hG : 0 < G) (hc : currentBands d a) (hu : v.val.abv (discr E) = 1)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ) :
    (sys.W v.val a.κ₀).cost (reducedPrior (first d a) pr l (markerTop d p) 0) ≤
      (sys.W v.val a.κ₀).cost ((first d a).background.scale
        (usedFraction G (markerTop d p) 0)) + markerTotal d a p v := by
  refine (sys.W_transfer v.val a.pos).cost_le_of_ub fun M => ?_
  rw [reducedPrior,zero_div,Test.read_add,marker_prefix_zero d a p v M pr l,
    sup_bot_eq,Test.read_add,sup_comm]
  exact Afford.attach (Afford.mono (marker_total_ub d a p v M hG hc hu) le_rfl bot_le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker_read_column
#print axioms Erdos366.Skeleton.Neutral.marker_total_ub
#print axioms Erdos366.Skeleton.Neutral.marker_prefix_zero
#print axioms Erdos366.Skeleton.Neutral.marker_cost
