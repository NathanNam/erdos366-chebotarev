import SK1622End
import SK1598Tap
import SK1595End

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
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000

theorem absorb1753 {g : ℝ} (hg : 6 ≤ g) :
    3 * (Real.log g)^3 + 2 + g^3 ≤ g^4 := by
  have one : 1 ≤ g := (by norm_num : (1:ℝ) ≤ 6).trans hg
  have hlog := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le one)).trans (sub_le_self g zero_le_one)
  have hl := pow_le_pow_left₀ (Real.log_nonneg one) hlog 3
  have hc := one_le_pow₀ one (n:=3)
  have ht := mul_le_mul_of_nonneg_left hg (zero_le_one.trans hc)
  linarith only [hl,hc,ht]

section

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem marked1753 {r : Run1530 d sys p₀ pr cap Z C shape current G}
    (hCG : C ≤ (G:ℝ) ∧ C*(Real.log G)^9 ≤ (G:ℝ))
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j : Fin (G^2)) :
    let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
    ∀ α c i, both268 d p α c i / (Module.finrank ℚ E:ℝ) ≤ (G:ℝ)^3 := by
  intro p α c i
  let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
  let s := letter1518 d ∘ word1509Wide d p₀ t q (α,c)
  let u := picks1509Wide d t j
  let R := (initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t)
  have rep : R.Perm (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old α)) :=
    r.represented t ht j (α,c)
  have col : both268 d p α c i = (R.map (mark1547 i)).sum := by
    rw [(rep.map (mark1547 i)).sum_eq,List.map_append,List.sum_append,
      labels1547,labels1547,both268]
  have bound : (R.map (mark1547 i)).sum ≤ (G:ℝ)^3 := by
    have hist : (R.map Erdos366.UniformStep.width).sum ≤ (G:ℝ)^3 :=
      history1622 r.B s u r.t r.cond.one r.caps hCG.1 (r.cond.poly.trans hCG.2)
        (t.length+1) ht
    rw [← allLeaves1575] at hist
    refine le_trans (Finset.single_le_sum (f:=fun l => (R.map (mark1547 l)).sum) ?_
       (Finset.mem_univ i)) hist
    intro l _
    exact List.sum_nonneg fun z hz => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      unfold mark1547
      split
      · exact Real.log_nonneg ((one_le_div x.pos).mpr x.order)
      · exact le_rfl
  have hr : 1 ≤ (Module.finrank ℚ E:ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)
  rw [col]
  exact (div_le_div_of_nonneg_right bound (zero_le_one.trans hr)).trans (div_le_self (by positivity) hr)

theorem leaf1753 (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
    let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
    ∀ α c i b z (φ : E →+* ℂ),
      ‖φ ((p.pkt α c).leaf i b z)‖ ≤ Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4) := by
  filter_upwards [actual1558 d sys p₀ pr cap Z C shape current seq, poly1622 C,
    (initial1514 d pr p₀ seq).2, eventually_ge_atTop 6] with G caps hCG hD hg r t ht j
  intro p α c i b z φ
  let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
  let cell := liveCell1552 d sys p₀ pr cap Z C shape current r t j α c
  have leaf := (caps r t ht j α c i).2 (cell.leaf.f (cell.back z) i) b φ
  have hs : share d i ≤ 1 := by
    unfold share
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have remaining : residual267 d p α c (reserveDepth d p₀ G) ≤ baseWidth1514 d pr p₀ G := by
    rw [← zone1547,← totalWidth1513Wide d p₀ t q α ⟨t.length,ht⟩ c]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hD.2.1)
  have hshare := (mul_le_mul_of_nonneg_left remaining (posShare1502 d i).le).trans
    (mul_le_of_le_one_left hD.2.2.1 hs)
  have hmark := marked1753 d sys p₀ pr cap Z C shape current (r:=r) hCG t ht j α c i
  have hslack := absorb1753 (g:=(G:ℝ)) (by exact_mod_cast hg)
  apply leaf.trans
  rw [Real.exp_le_exp,omega1558]
  linarith only [hshare,hmark,hslack]

theorem heights1753 (seq : splitSequence E pr p₀) (K : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      heights d (schedule1530 d sys p₀ pr cap Z C shape current r t j).p 3 := by
  filter_upwards [leaf1753 d sys p₀ pr cap Z C shape current seq,
    height1622 d sys p₀ pr cap Z C shape current seq K,
    (initial1514 d pr p₀ seq).1.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop 0] with G hj ho hW hg r hk t ht j
  have one : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have hw := (div_le_iff₀ (show 0 < (G:ℝ)^100 by positivity)).mp hW.le
  have err := pow_le_pow_right₀ one (by decide : 4 ≤ 100)
  have bound : Real.exp (baseWidth1514 d pr p₀ G + (G:ℝ)^4) ≤ Real.exp (3*(G:ℝ)^100) := by
    apply Real.exp_le_exp.mpr
    linarith only [hw,err]
  intro α c z b φ
  exact ⟨(ho r hk t ht j α c b z φ.toRingHom).trans bound,
    fun i => (hj r t ht j α c i b z φ.toRingHom).trans bound⟩

end

theorem retainHeight1753 {T : Type} [Fintype T] (p : Plan (blank1593 d T) G)
    {D : ℝ} (h : heights (blank1593 d T) p D) :
    heights d (separated1598 d (retain1595 d T p)) D := by
  exact fun α c => h α (letters1595 d T c)

local notation "D₀" => blank1593 d (Extra (Padded d))

theorem selected1753 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L) (seq : splitSequence E pr p₀) (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G),
      sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r →
      ∀ (t : List (Move1493Wide D₀ G cap)), t.length < G → ∀ j : Fin (G^2),
      heights d (separated1598 d (retain1595 d (Extra (Padded d))
        (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)) D := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [heights1753 D₀ sys p₀ pr cap Z C shape current seq K]
    with G hh r hk t ht j
  exact retainHeight1753 d _ (hh r hk t ht j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absorb1753
#print axioms Erdos366.Skeleton.Neutral.marked1753
#print axioms Erdos366.Skeleton.Neutral.leaf1753
#print axioms Erdos366.Skeleton.Neutral.heights1753
#print axioms Erdos366.Skeleton.Neutral.retainHeight1753
#print axioms Erdos366.Skeleton.Neutral.selected1753
