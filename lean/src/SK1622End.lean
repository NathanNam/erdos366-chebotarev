import SK1622Width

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
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem height1622 (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
    sharpRun1552 d sys p₀ pr cap Z C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ (j : Fin (G^2)),
    let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
    ∀ α c b z (φ : E →+* ℂ),
      ‖φ ((p.pkt α c).value b z)‖ ≤ Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4) := by
  filter_upwards [column1558 d sys p₀ pr cap Z C shape current seq K, poly1622 C,
      (initial1514 d pr p₀ seq).2] with G hcol hCG hD r hk t ht j
  intro p α c b z φ
  let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
  let s := letter1518 d ∘ word1509Wide d p₀ t q (α,c)
  let u := picks1509Wide d t j
  let R := (initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t)
  have rep : R.Perm (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old α)) :=
    r.represented t ht j (α,c)
  have columns (l : L) : both268 d p α c l = (R.map (mark1547 l)).sum := by
    rw [(rep.map (mark1547 l)).sum_eq,List.map_append,List.sum_append,
      labels1547,labels1547,both268]
  have total : (∑ l, both268 d p α c l) ≤ (G:ℝ)^3 := by
    simp_rw [columns]
    rw [allLeaves1575]
    exact history1622 r.B s u r.t r.cond.one r.caps hCG.1 (r.cond.poly.trans hCG.2)
      (t.length+1) ht
  have hr : 1 ≤ (Module.finrank ℚ E:ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)
  have marks : (∑ l, both268 d p α c l) / (Module.finrank ℚ E:ℝ) ≤ (G:ℝ)^3 :=
    (div_le_div_of_nonneg_right total (zero_le_one.trans hr)).trans (div_le_self (by positivity) hr)
  have remaining : residual267 d q.p α c (reserveDepth d p₀ G) ≤ baseWidth1514 d pr p₀ G := by
    rw [← zone1547,← totalWidth1513Wide d p₀ t q α ⟨t.length,ht⟩ c]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hD.2.1)
  apply (hcol r hk t ht j α c z b φ).trans
  rw [Real.exp_le_exp,add_assoc]
  exact add_le_add remaining (absorb1622 r.cond.two marks)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.height1622
