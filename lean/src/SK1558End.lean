import SK1558Actual
import SK1558Poly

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
open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder Global366.GainLink.Packet
open Erdos366.RawPacket Module
open scoped BigOperators NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

open Erdos366.ShadowGate

omit [IsGalois ℚ E] in
theorem output1558 (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (K : ℝ),
    sharpRun1552 d sys p₀ pr cap Z C shape current K r →
    ∀ (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let q := schedule1530 d sys p₀ pr cap Z C shape current r path j
    ∀ (a : Fin q.p.A) (c : Alphabet d) y i (σ : E →+* ℂ),
      ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (Erdos366.ShadowHeight.total (omega1558 d q.p a c (reserveDepth d p₀ G)) r.tree +
        ((nodes r.tree:ℝ)+1)*2 + Erdos366.SameGate.lossFactor (nodes r.tree) (finrank ℚ E)
          K (primes1514 pr) * (Real.log G)^5) := by
  filter_upwards [actual1558 d sys p₀ pr cap Z C shape current seq] with G h r K hk path hp j
  intro q a c
  exact liveBound1552 d sys p₀ pr cap Z C shape current r hk path j a c
    (omega1558 d q.p a c (reserveDepth d p₀ G)) 2 (h r path hp j a c)

omit [IsGalois ℚ E] in
theorem uniform1558 (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
    sharpRun1552 d sys p₀ pr cap Z C shape current K r →
    ∀ (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let q := schedule1530 d sys p₀ pr cap Z C shape current r path j
    ∀ (a : Fin q.p.A) (c : Alphabet d) y i (σ : E →+* ℂ),
      ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (Erdos366.ShadowHeight.total (omega1558 d q.p a c (reserveDepth d p₀ G)) shape +
          (G:ℝ)^(1/8:ℝ)) := by
  filter_upwards [output1558 d sys p₀ pr cap Z C shape current seq,
    poly1558 (((nodes shape:ℝ)+1)*2)
      (Erdos366.SameGate.lossFactor (nodes shape) (finrank ℚ E) K (primes1514 pr))]
    with G h small r hk path hp j
  intro q a c y i σ
  have hb := h r K hk path hp j a c y i σ
  obtain ⟨h₁,h₂⟩ := aligned1558 r.aligned (omega1558 d q.p a c (reserveDepth d p₀ G))
  rw [h₁,h₂,add_assoc] at hb
  exact hb.trans (Real.exp_le_exp.mpr (add_le_add le_rfl small))

open Erdos366.ShadowHeight Erdos366.RawPacket Module

theorem sum1558 {t : Tree L Unit} (sep : Erdos366.SameGate.Separate t)
    (all : ∀ i, occurs i t) (w : L → ℝ) : Erdos366.ShadowHeight.total w t = ∑ i, w i := by
  have aux : ∀ q : Tree L Unit, Erdos366.SameGate.Separate q →
      Erdos366.ShadowHeight.total w q = ∑ i, if occurs i q then w i else 0 := by
    intro q
    induction q with
    | leaf J n =>
      intro _
      rw [Finset.sum_eq_single n]
      · exact (ite_eq_left (show occurs n (Tree.leaf J n) from rfl)).symm
      · intro i _ hne
        exact ite_eq_right (show ¬occurs i (Tree.leaf J n) from Ne.symm hne)
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))
    | node J m l r il ir =>
      intro h
      rw [Erdos366.ShadowHeight.total,il h.1,ir h.2.1,←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h₀ : occurs i l
      · simp [occurs,h₀,h.2.2 i h₀]
      · simp [occurs,h₀]
  simpa only [all,ite_true] using aux t sep

omit [IsGalois ℚ E] in
theorem total1558 {t : Tree L Unit} (sep : Erdos366.SameGate.Separate t)
    (all : ∀ i, occurs i t) (hs : ∀ i, Erdos366.SameGate.share t i = share d i)
    (p : Plan d G) (a : Fin p.A) (c : Alphabet d) (D : ℝ) :
    Erdos366.ShadowHeight.total (omega1558 d p a c D) t =
      residual267 d p a c D + (∑ i, both268 d p a c i)/(finrank ℚ E:ℝ) := by
  have plain : (∑ i, share d i * residual267 d p a c D) = residual267 d p a c D := by
    rw [←sum1558 sep all]
    have hl := Erdos366.SameGate.sum_width sep (fun i => share d i * residual267 d p a c D)
      (residual267 d p a c D) 0 (fun i _ => by rw [hs,add_zero])
    simpa only [mul_zero,add_zero] using hl
  simp only [sum1558 sep all,omega1558,Finset.sum_add_distrib,plain,Finset.sum_div]

omit [IsGalois ℚ E] in
theorem column1558 (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
    sharpRun1552 d sys p₀ pr cap Z C shape current K r →
    ∀ (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
    let q := schedule1530 d sys p₀ pr cap Z C shape current r path j
    ∀ (a : Fin q.p.A) (c : Alphabet d) y i (σ : E →+* ℂ),
      ‖σ ((q.p.pkt a c).value i y)‖ ≤ Real.exp
        (residual267 d q.p a c (reserveDepth d p₀ G) +
          (∑ i, both268 d q.p a c i)/(finrank ℚ E:ℝ) +
          (G:ℝ)^(1/8:ℝ)) := by
  filter_upwards [uniform1558 d sys p₀ pr cap Z C shape current seq K] with G h r hk path hp j
  intro q a c y i σ
  have hb := h r hk path hp j a c y i σ
  have ht := (aligned1558 r.aligned (omega1558 d q.p a c (reserveDepth d p₀ G))).2
  rw [←ht,total1558 d r.sep r.all r.shares] at hb
  exact hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.output1558
#print axioms Erdos366.Skeleton.Neutral.uniform1558
#print axioms Erdos366.Skeleton.Neutral.sum1558
#print axioms Erdos366.Skeleton.Neutral.total1558
#print axioms Erdos366.Skeleton.Neutral.column1558
