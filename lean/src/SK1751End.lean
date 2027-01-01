import SK1635End
import SK1601End
import SK1511End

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
open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width)
open Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000

variable {k e : ℕ} (B : Board L E G k e) (picks : Picks G)

omit [Fintype L] in
theorem constant1751 (s : Signs G k) (m : ℕ) (hm : m ≤ G)
    (z : Erdos366.Phases.Raw (lengthOf B) L E) (hz : z ∈ initial B s picks m) :
    ∃ i : Fin (k+1), z ∈ initial B (fun _ => i) picks m := by
  induction m with
  | zero => simp [initial] at hz
  | succ m ih =>
    let a : Fin G := ⟨m,hm⟩
    rcases List.mem_append.mp ((install1510 B a s picks).mem_iff.mp hz) with h|h
    · exact ⟨s a, (install1510 B a (fun _ => s a) picks).mem_iff.mpr
        (List.mem_append.mpr (.inl h))⟩
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,hi⟩ := ih a.isLt.le h
      exact ⟨i,(install1510 B a (fun _ => i) picks).mem_iff.mpr
        (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hi))))⟩
    · exact ⟨0,(install1510 B a (fun _ => 0) picks).mem_iff.mpr
        (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h))))⟩

omit [Fintype L] in
theorem bandCount1751 (t : Fin (lengthOf B) → ℝ) (a : Fin G) {C : ℝ}
    (hc : 1 ≤ C) (caps : Caps B C) (U : Labels E L)
    (mem : ∀ z ∈ U, ∃ s : Signs G k, entry1502 G 1 one_pos z ∈
      (oldRaw1511 B a s picks).map (Erdos366.Phases.shift t)) :
    (U.card : ℝ) ≤ (((k:ℝ)+1)*C)*G := by
  let F := entry1502 (L:=L) (E:=E) G 1 one_pos
  let V (i : Fin (k+1)) := ((initial B (fun _ => i) picks (a.val+1)).map
    (Erdos366.Phases.shift t)).toFinset
  have sub : U.image F ⊆ Finset.univ.biUnion V := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s,hs⟩ := mem z hz
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hs
    have hh := (install1510 B a s picks).mem_iff.mpr
      (List.mem_append.mpr (Or.inr hu))
    obtain ⟨i,hi⟩ := constant1751 B picks s (a.val+1) a.isLt u hh
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨u,hi,he⟩)⟩
  have hle : U.card ≤ ∑ i, (V i).card := by
    rw [← Finset.card_image_of_injective U (show Function.Injective F from inject1517 G 1 one_pos)]
    exact (Finset.card_le_card sub).trans Finset.card_biUnion_le
  refine (Nat.cast_le (α:=ℝ) |>.mpr hle).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin (k+1), C * G := by
      refine Finset.sum_le_sum fun i _ => ?_
      have bound : ((V i).card : ℝ) ≤
          ((initial B (fun _ => i) picks (a.val+1)).length : ℝ) := by
        apply Nat.cast_le.mpr
        simpa only [V,List.length_map] using List.toFinset_card_le
          ((initial B (fun _ => i) picks (a.val+1)).map (Erdos366.Phases.shift t))
      exact bound.trans (((before_level B (fun _ => i) picks t hc caps
        (a.val+1) a.isLt).1).trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr a.isLt) (zero_le_one.trans hc)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

omit [Fintype L] in
theorem bandRange1751 (t : Fin (lengthOf B) → ℝ) (a : Fin G) (j : Fin (G^2))
    {C θ : ℝ} (hc : 1 ≤ C) (caps : Caps B C) (ht : θ ≤ G)
    (poly : top k (Real.log G) ≤ C * Real.log G ^ 9)
    (gap : ∀ i l, i < l → t i + 4*(G:ℝ) < t l)
    (c : L → ℝ) (pos : ∀ l, 0 < c l) (small : ∀ l, |Real.log (c l)| ≤ (G:ℝ)/2)
    (z : L × Gal(E/ℚ) × Band) (s : Signs G k)
    (mem : entry1502 G 1 one_pos z ∈ (oldRaw1511 B a s picks).map (Erdos366.Phases.shift t)) :
    Real.exp (t (site1512 B j a) + θ) * Real.exp G < c z.1 * z.2.2.lo ∧
    1 / (((k:ℝ)+1)*C) ≤ logSize z.2.2 ∧ logSize z.2.2 ≤ (((k:ℝ)+1)*C) * (Real.log G)^9 := by
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp mem
  have fact := oldFacts1511 B a s picks hc caps u hu
  have placed : site1512 B j a < u.1 := by
    rcases List.mem_append.mp hu with hp|hf
    · exact (previous1511 B a j s picks hc caps u hp).1
    · exact (fillsOwner1511 B a j u hf).2
  have hC : 0 < C := zero_lt_one.trans_le hc
  have bigger : C ≤ ((k:ℝ)+1)*C :=
    le_mul_of_one_le_left hC.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have size : width u.2 = logSize z.2.2 := by
    rw [← width_shift t u,eq]
    simp only [width,entry1502,one_mul,Erdos366.Skeleton.Calibration.logSize]
  refine ⟨?_,?_,?_⟩
  · have lo := shift_lo t u
    rw [eq] at lo
    simp only [entry1502,one_mul] at lo
    apply (Real.log_lt_log_iff (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (mul_pos (pos _) z.2.2.pos)).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp,Real.log_exp,Real.log_mul (pos _).ne' z.2.2.pos.ne',lo]
    linarith only [gap _ _ placed,ht,(abs_le.mp (small z.1)).1,fact.1.1,Nat.cast_nonneg (α:=ℝ) G]
  · rw [← size]
    exact (one_div_le_one_div_of_le hC bigger).trans fact.2.2.1
  · rw [← size]
    have hl : 0 ≤ Real.log G := Real.log_nonneg
      (Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.zero_le a.val |>.trans_lt a.isLt)))
    exact fact.2.2.2.trans (poly.trans (mul_le_mul_of_nonneg_right bigger (pow_nonneg hl _)))

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)

theorem bands1751 (current : ↥d.positiveMass → Labels E L)
    (r : Run1530 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
    (ht : t.length < G) (j : Fin (G^2)) (hg : offset1518 d ≤ G) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    oldBands d q.p (((symbols1518 d:ℝ)+1)*C) 9 := by
  intro q
  let a : Fin G := ⟨t.length,ht⟩
  let u := picks1509Wide d t j
  let W := Finset.univ.biUnion q.p.old
  have mem : ∀ z ∈ W, ∃ s : Signs G (symbols1518 d),
      entry1502 G 1 one_pos z ∈ (oldRaw1511 r.B a s u).map (Erdos366.Phases.shift r.t) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    let v := word1509Wide d p₀ t q (i,reserveCol187 d)
    let s := letter1518 d ∘ v
    have hs : s a = 0 := by
      have he : v a = reserveCol187 d := putHere1509 a (q.word i) (reserveCol187 d)
      rw [show s a = letter1518 d (v a) from rfl,he]
      rfl
    have blank : requested1510 r.B (s a) a (u a) = [] := by
      rw [hs,requestMap1511]
      simp [original1511]
      exact fun l g _ => r.B.blank (l,g)
    have rep : ((initial r.B s u (a.val+1)).map (Erdos366.Phases.shift r.t)).Perm
        (list1502 G q.p.κ₀ q.p.pos (now d q.p (reserveCol187 d)) ++
          list1502 G 1 one_pos (q.p.old i)) := r.represented t ht j (i,reserveCol187 d)
    have h := (install1510 r.B a s u).map (Erdos366.Phases.shift r.t)
    rw [blank,List.nil_append] at h
    exact ⟨s,h.mem_iff.mp (rep.mem_iff.mpr (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hi,rfl⟩))))⟩
  refine ⟨bandCount1751 r.B u r.t a r.cond.one r.caps W mem,?_⟩
  intro i z hz
  obtain ⟨s,hs⟩ := mem z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩)
  have scale : q.p.κ₀ = Real.exp (r.t (site1512 r.B j a) + offset1518 d) := by
    change amplitudeAt1512Wide d r.B r.t t j (offset1518 d) = _
    rw [amplitudeAt1512Wide,dite_eq_left ht]
  rw [scale]
  exact bandRange1751 r.B u r.t a j r.cond.one r.caps hg r.cond.poly r.pl.2.1.2.1
    (share d) r.cond.pos r.cond.small z s hs

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem oldBands1751 (current : ↥(D₀).positiveMass → Labels E L) (hc : 1 ≤ C) :
    ∃ (A : ℝ) (m : ℕ), 0 < A ∧ ∀ᶠ G : ℕ in atTop,
      ∀ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
        (t : List (Move1493Wide D₀ G cap)) (_ : t.length < G) (j : Fin (G^2)),
      oldBands d (separated1598 d (retain1595 d Y₀
        (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)) A m := by
  have c : 0 < C := zero_lt_one.trans_le hc
  refine ⟨((symbols1518 D₀:ℝ)+1)*C,9,by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (offset1518 D₀))] with G hG
  intro r t ht j
  exact bands1751 D₀ sys p₀ pr cap Z C shape current r t ht j hG

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.constant1751
#print axioms Erdos366.Skeleton.Neutral.bandCount1751
#print axioms Erdos366.Skeleton.Neutral.bandRange1751
#print axioms Erdos366.Skeleton.Neutral.bands1751
#print axioms Erdos366.Skeleton.Neutral.oldBands1751
