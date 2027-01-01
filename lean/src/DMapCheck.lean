import DMapPrices

/-! Claude's review file for the Theorem D map. It adds no definition to the
project and proves only the bookkeeping implications that the map describes in
words. None of these theorems proves any of the open statements. -/
namespace Erdos366.DMapCheck
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

/-! ### The chain of section 7 of the map -/

theorem window_size {a : ℕ} (h : Window a) : 36 ≤ a :=
  le_trans (by norm_num) h.1.size

/-- `OneD` gives the gap statement at 0.023846. -/
theorem gap_of_oneD (h : OneD) : GapGoal := by
  intro a hw
  have hg := any_of_gap (gap_of_certificate (h a hw))
  have e : (0.023835 + 0.000001 + 0.000010 : ℝ) = 0.023846 := by norm_num
  rwa [e] at hg

/-- The gap statement gives the trace bound on the window. -/
theorem trace_of_gap (h : GapGoal) : TraceGoal := by
  intro a hw
  have ha := window_size hw
  exact value_of_any ha (by omega) (Or.inr (by omega)) (h a hw)

/-- The trace bound on the window is the second premise of `Thue366.sufficient`. -/
theorem end_of_trace (scan : Thue366.NoncubeScan) (h : TraceGoal) :
    ¬ ∃ n : ℕ, 0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  Thue366.sufficient scan (fun a h1 h2 h3 h4 => h a ⟨h1,h2,h3,h4⟩)

/-- The trace premise of `Thue366.sufficient` from the one open comparison; no finite hypothesis. -/
theorem trace_of_oneD (h : OneD) : TraceGoal := trace_of_gap (gap_of_oneD h)

/-- `SplitD` also gives the gap statement. -/
theorem gap_of_splitD (h : SplitD) : GapGoal := by
  intro a hw
  obtain ⟨ε,τ,hs,hc⟩ := h a hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,hg⟩ := gap_of_certificate hc
  exact any_of_gap ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,by linarith⟩

/-- The whole chain: the one open comparison and the finite hypothesis. -/
theorem end_of_oneD (scan : Thue366.NoncubeScan) (h : OneD) :
    ¬ ∃ n : ℕ, 0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  end_of_trace scan (trace_of_gap (gap_of_oneD h))

/-! ### `OneD` is a consequence of the universal comparison -/

theorem oneD_of_length (hc : LengthComparison) : OneD := by
  intro a hw
  have ha := window_size hw
  exact cert_of_length hc ha (by omega) (Or.inr (by omega)) (by norm_num) (by norm_num)

theorem oneD_of_positive (hc : PositiveComparison) : OneD :=
  oneD_of_length (length_of_positive hc)

theorem splitD_of_oneD (h : OneD) : SplitD :=
  fun a hw => ⟨0.000001, 0.000010, by norm_num, h a hw⟩

/-! ### The graph statements of section 3.1 -/

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

/-- `paid` is the right side of `ApproxLength` without the tolerance. -/
theorem approx_iff_paid (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n) (W : Family F) (τ : ℝ) :
    ApproxLength d Y W τ ↔
      (∑' p, d.lengthPrime Y p) ≤ DMap.paid d W + τ * (Module.finrank ℚ F * Orders.J n) := by
  unfold ApproxLength DMap.paid
  exact Iff.rfl

/-- A fit and the graph inequality for the same padding give the frame inequality. -/
theorem frame_of_parts (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n) (W : Family F) (g : Padding d) {ρ η : ℝ}
    (hf : graphPrice d W g ≤ DMap.paid d W + ρ * (Module.finrank ℚ F * Orders.J n))
    (hg : GraphAt d Y W g η) : OneFrame d Y W (ρ + η) := by
  unfold OneFrame
  rw [approx_iff_paid]
  unfold GraphAt at hg
  linarith

theorem frame_of_matched (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n) (W : Family F) {b : ℝ}
    (h : Matched d Y W b) : OneFrame d Y W b := by
  obtain ⟨g,η,hg,hf⟩ := h
  have := frame_of_parts d Y W g hf hg
  rwa [sub_add_cancel] at this

/-- Conversely the frame inequality gives `Matched` as soon as there is any padding
at all. So `Matched` by itself is a restatement, as the map says. -/
theorem matched_of_frame (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n) (W : Family F) {b : ℝ} (hn : 0 < n)
    (g : Padding d) (h : OneFrame d Y W b) : Matched d Y W b := by
  have hN : (0:ℝ) < Module.finrank ℚ F * Orders.J n :=
    mul_pos (by exact_mod_cast Module.finrank_pos) (by unfold Orders.J; positivity)
  unfold OneFrame at h
  rw [approx_iff_paid] at h
  refine ⟨g, ((∑' p, d.lengthPrime Y p) - graphPrice d W g) /
    (Module.finrank ℚ F * Orders.J n), ?_, ?_⟩
  · unfold GraphAt
    rw [div_mul_cancel₀ _ hN.ne']
    linarith
  · rw [sub_mul, div_mul_cancel₀ _ hN.ne']
    linarith

/-! ### From the batch statements to `OneD` -/

/-- A padded record with the comparison gives a recorded deficit that is small at a stable mark. -/
theorem record_of_pad {ε ρ η : ℝ} (hn : 0 < n)
    (h : PadRecord x y T n ε ρ η True) :
    ∃ v, Recorded x y T n ε v ∧ (SlotStable x y T → v ≤ ρ + η) := by
  obtain ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,hs⟩ := h
  refine ⟨deficit d Y T, ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,rfl⟩, fun st => ?_⟩
  obtain ⟨g,hf,hg⟩ := hs st
  exact (deficit_le d Y T hn _).2 (frame_of_parts d Y T g hf (hg trivial))

omit [IsGalois ℚ F] in
theorem mean_le {Z : F} {U : Idx → F} {V : Idx → Family F} {v : Idx → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ i, SlotStable (lhsMark U i) (rhsMark Z U i) (V i) → v i ≤ t) :
    meanDeficit Z U V v ≤ t := by
  unfold meanDeficit
  have h1 : ∑ i ∈ active Z U V, v i ≤ ∑ _i ∈ active Z U V, t :=
    Finset.sum_le_sum (fun i hi => h i (by
      unfold active at hi
      exact (Finset.mem_filter.1 hi).2))
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hh := card_le_univ (active Z U V)
  rw [cardIdx] at hh
  have hh' : ((active Z U V).card:ℝ) ≤ 24 := by exact_mod_cast hh
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- Both inequalities on one selection give `OneD`. -/
theorem oneD_of_graphBatch (h : GraphBatch) : OneD := by
  intro a hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,n,w,hn,he,hp,hm⟩ := h a hw
  choose v hv1 hv2 using fun i => record_of_pad hn (hp i)
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,n,w,v,hn,he,hv1,hm,?_⟩
  have e : (0.000005 + 0.000005 : ℝ) = 0.000010 := by norm_num
  exact mean_le (by norm_num) (fun i st => by rw [← e]; exact hv2 i st)

/-- The graph inequality as the source states it: for every padding of every
regular presentation with exact local data. This is a statement, not a theorem. -/
def GraphAll : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (x y : F) (T : Family F) (n : ℕ)
    (P S L : Type) [Fintype P] [Fintype S] [Fintype L] (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n), d.Regular → d.ExactFamily Y T →
    SlotStable x y T → 0 < n → Even n → ∀ g : Padding d, GraphAt d Y T g 0

theorem record_of_fit {ε ρ η : ℝ} (hall : GraphAll) (hn : 0 < n) (he : Even n)
    (h : PadRecord x y T n ε ρ η False) :
    ∃ v, Recorded x y T n ε v ∧ (SlotStable x y T → v ≤ ρ) := by
  obtain ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,hs⟩ := h
  refine ⟨deficit d Y T, ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,rfl⟩, fun st => ?_⟩
  obtain ⟨g,hf,_⟩ := hs st
  have := frame_of_parts d Y T g hf (hall F x y T n P S L d Y hreg hy st hn he g)
  rw [add_zero] at this
  exact (deficit_le d Y T hn _).2 this

/-- With the graph inequality for all paddings, the fit on one selection is enough,
whichever paddings witness it. -/
theorem oneD_of_fitBatch (hall : GraphAll) (h : FitBatch) : OneD := by
  intro a hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,n,w,hn,he,hp,hm⟩ := h a hw
  choose v hv1 hv2 using fun i => record_of_fit hall hn he (hp i)
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,n,w,v,hn,he,hv1,hm,?_⟩
  exact mean_le (by norm_num) (fun i st => (hv2 i st).trans (by norm_num))

/-! ### The two alternatives with signed means -/

/-- `NetD` gives the gap statement, by `mean_balance`. -/
theorem gap_of_netD (h : NetD) : GapGoal := by
  intro a hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,n,w,v,hn,he,hb,hsum⟩ := h a hw
  obtain ⟨u',hu1,_,heq⟩ := mean_balance (nr_lifts hr hl) hv.allowed hn he hb
  apply any_of_gap
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,?_⟩
  have hmono : meanDeficit z u V u' ≤ meanDeficit z u V w := by
    unfold meanDeficit
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hu1 i)) (by norm_num)
  linarith

omit [IsGalois ℚ F] in
theorem mean_mono {Z : F} {U : Idx → F} {V : Idx → Family F} {v t : Idx → ℝ}
    (h : ∀ i, SlotStable (lhsMark U i) (rhsMark Z U i) (V i) → v i ≤ t i) :
    meanDeficit Z U V v ≤ meanDeficit Z U V t := by
  unfold meanDeficit
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i hi => h i ?_)) (by norm_num)
  unfold active at hi
  exact (Finset.mem_filter.1 hi).2

/-- The signed-mean version of the two graph statements gives `OneD`. -/
theorem oneD_of_meanGraph (h : MeanGraph) : OneD := by
  intro a hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,n,w,ρ,η,hn,he,hp,hm,hd⟩ := h a hw
  choose v hv1 hv2 using fun i => record_of_pad hn (hp i)
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,n,w,v,hn,he,hv1,hm,?_⟩
  exact (mean_mono hv2).trans hd

/-- The packet term of the frame price is the two packet terms of the graph price
less the term that the scaling produces. -/
theorem costs_split (d : Presentation x y P S L n) :
    d.packetCosts = leafEnergy d + packetContact d -
      ∑ j, B (counts d.marked j) * R (counts d.marked j) / (Module.finrank ℚ F : ℝ) := by
  unfold Presentation.packetCosts leafEnergy packetContact
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-! ### The ledger of section 3.2 -/

/-- The seven price inequalities for one set of readings add up to the graph inequality. -/
theorem graph_of_cuts (d : Presentation x y P S L n)
    (Y : System F (Module.finrank ℚ F) n) (W : Family F) (g : Padding d)
    (r : Readings L) {η : ℝ} (h : CostCuts d Y W g r η) : GraphAt d Y W g η := by
  obtain ⟨a,b,c,k,l,m,hh,h1,h2,h3,h4,h5,h6,h7,hs⟩ := h
  unfold Neutral at h1
  unfold PureCeiling at h2
  unfold MarkerCeiling at h3
  unfold OldFloor at h4
  unfold PriorFloor at h5
  unfold ExchangeFloor at h6
  unfold ColdCeiling at h7
  unfold GraphAt graphPrice
  linarith

end
end Erdos366.DMapCheck

#print axioms Erdos366.DMapCheck.end_of_oneD
#print axioms Erdos366.DMapCheck.oneD_of_positive
#print axioms Erdos366.DMapCheck.frame_of_matched
#print axioms Erdos366.DMapCheck.matched_of_frame
#print axioms Erdos366.DMapCheck.oneD_of_graphBatch
#print axioms Erdos366.DMapCheck.oneD_of_fitBatch
#print axioms Erdos366.DMapCheck.gap_of_netD
#print axioms Erdos366.DMapCheck.oneD_of_meanGraph
#print axioms Erdos366.DMapCheck.graph_of_cuts
#print axioms Erdos366.DMapCheck.trace_of_oneD
#print axioms Erdos366.DMapCheck.gap_of_splitD
#print axioms Erdos366.DMapCheck.costs_split
