import SK162Marker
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

private theorem marker_sup_eq_sum {T : Type} (s : Finset T) (ne : s.Nonempty) (f : T → ℝ → ℝ)
    (hn : ∀ i ∈ s, ∀ r, 0 ≤ f i r)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ r, f i r ≠ 0 → f j r ≠ 0 → i = j) :
    s.sup' ne f = fun r => ∑ i ∈ s, f i r := by
  funext r
  rw [Finset.sup'_apply]
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' ne (fun j => f j r)
  rw [he]
  symm
  refine sum_eq_single_of_mem i hi fun j hj hji => ?_
  by_contra h
  have hpos : 0 < f j r := lt_of_le_of_ne (hn j hj r) (Ne.symm h)
  have hle := Finset.le_sup' (fun j => f j r) hj
  rw [he] at hle
  exact hji (hd j hj i hi r h (hpos.trans_le hle).ne')

omit [IsGalois ℚ E] in
/-- A marker can use every disjoint subwindow already supplied by B.
At each frequency their join is the sum, so their savings add exactly.
If there is no overlap we use the ordinary cost bound. -/
theorem marker_join {v : FinPlace E} {κ : ℝ} {Z : ScaledModel v κ}
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (w : Win E A) (D : Band)
    {h : ℝ} (hh : 0 ≤ h) (B : Read Z.series (fun _ => A)) {T : Type}
    (s : Finset T) (f : T → ℝ → ℝ) (hn : ∀ i ∈ s, ∀ r, 0 ≤ f i r)
    (hw : ∀ i ∈ s, Window 0 (f i))
    (hle : ∀ i ∈ s, ∀ r, 0 < r → f i r ≤ D.up 0 h r)
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ r, f i r ≠ 0 → f j r ≠ 0 → i = j)
    (hs : ∀ i ∈ s, ∀ (W : World Z.series) x, W.Sees B x →
      Z.RealizesProfile W w.cut (f i) (fun n ω => w.x (x n ω))) :
    Afford (w.read Z D h 0) B (w.cut.J.mass * (D.len * h - ∑ i ∈ s, ∫ r, f i r ∂logHaar)) := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · rw [sum_empty,sub_zero]
    have hu : Afford (w.read Z D h 0) ⊥ (w.cut.J.mass * (D.len * h)) := by
      simpa only [zero_mul,add_zero,Afford] using! Win.read_ub_bot Z w (D := D) hh (le_refl 0)
    exact hu.mono le_rfl bot_le
  have hwin : Window 0 (s.sup' ne f) :=
    Finset.sup'_induction ne f (fun _ hf _ hg => hf.sup hg) hw
  have hint (i) (hi : i ∈ s) : Integrable (f i) logHaar := by
    simpa only [sub_zero] using (hw i hi).logIntegrable
  rw [← integral_finsetSum s hint,← marker_sup_eq_sum s ne f hn hd]
  refine Afford.win w D hh hwin ?_ ?_
  · intro r hr
    rw [Finset.sup'_apply]
    exact (Finset.sup'_le_iff ne _).mpr fun i hi => hle i hi r hr
  · intro W x hx
    refine ScaledModel.RealizesProfile.of_cover (s := s) (f := f)
      (fun i hi => hs i hi W x hx) (fun i hi => (hw i hi).toRadial) hwin.toRadial ?_
    intro r _
    rw [Finset.sup'_apply]
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' ne (fun j => f j r)
    exact ⟨i,hi,he.le⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker_join
