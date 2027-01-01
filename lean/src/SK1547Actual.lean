import SK1547History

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
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.RunFactors (Added Frame Slot)
open Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.Phases Erdos366.GroupOrder Global366.GainLink.Packet
open Erdos366.RawPacket Module
open scoped BigOperators NumberField
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

def eta1547 (E : Type) [Field E] [NumberField E] (C : ℝ) (G : ℕ) :=
  ((G:ℝ) * C) * toll1547 E G

omit [IsGalois ℚ E] in
theorem zone1547 (p : Plan d G) (a : Fin p.A) (c : Alphabet d) (D : ℝ) :
    p.width a + (if c ∈ zone1497 d then -D else 0) = residual267 d p a c D := by
  rcases c with u|v|b
  · have h : Sum.inl u ∉ zone1497 d := by
      intro ht
      obtain ⟨x,_,eq⟩ := Finset.mem_map.mp ht
      change Sum.inr (Sum.inr x) = (Sum.inl u : Alphabet d) at eq
      cases eq
    rw [ite_eq_right h,add_zero]
    rfl
  · have h : Sum.inr (Sum.inl v) ∉ zone1497 d := by
      intro ht
      obtain ⟨x,_,eq⟩ := Finset.mem_map.mp ht
      change Sum.inr (Sum.inr x) = (Sum.inr (Sum.inl v) : Alphabet d) at eq
      cases eq
    rw [ite_eq_right h,add_zero]
    rfl
  · have h : Sum.inr (Sum.inr b) ∈ zone1497 d :=
      Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩
    rw [ite_eq_left h,← sub_eq_add_neg]
    rfl

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem actual1547 (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (path : List (Move1493Wide d G cap)) (hp : path.length < G) (j : Fin (G^2)) :
    let p := (offers1530 d sys p₀ pr cap Z C shape current r path j).p
    ∀ (a : Fin p.A) (c : Alphabet d),
      let w := residual267 d p a c (reserveDepth d p₀ G)
      0 ≤ w ∧ ∃ A : L → Finset (Fin (batch G) → 𝓞 E),
        (∀ i z, leafVector267 d p a c i z ∈ A i) ∧
        ∀ i, Real.log (A i).card / (batch G:ℝ) ≤
          finrank ℚ E * share d i * w + both268 d p a c i + eta1547 E C G := by
  intro p a c w
  let U := recorded1515Wide d p₀ cap (baseWidth1514 d pr p₀ G) r.start current r.B r.t
    (offset1518 d) r.old
  let q := U path j
  let x₀ : Fin G := ⟨path.length,hp⟩
  let word := word1509Wide d p₀ path q (a,c)
  let b := r.start (reserveIndex1513 d word)
  let s := letter1518 d ∘ word
  let k := picks1509Wide d path j
  let N := path.length+1
  let z := frames r.B s r.F r.M (toFrame1505 b) N
  let out := fromFrame1505 z
  have hg := Nat.zero_lt_of_lt hp
  obtain ⟨_,_,_,_,prices⟩ := r.prices path q a x₀ c
  have base (i : L) : Real.log (Nat.card ↥(b.leaf.L i)) =
      (batch G:ℝ)*finrank ℚ E*(share d i*w) := by
    dsimp only [w]
    rw [← zone1547]
    exact (prices i).2.2.1
  have hw : 0 ≤ w := by
    obtain ⟨i,_,_⟩ := Erdos366.BillGate.deepest r.tree r.sep
    have pos : 0 < Real.log (Nat.card ↥(b.leaf.L i)) := (prices i).2.1
    rw [base i] at pos
    have hs := r.cond.pos i
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hs.le h.le))) pos
  let : ∀ i, Fintype ↥(out.leaf.L i) := out.leaf.fin
  let A := fun i => (out.leaf.L i).toFinset
  refine ⟨hw,A,?_,?_⟩
  · intro i y
    exact Set.mem_toFinset.mpr (out.leaf.f (out.back y) i).property
  intro i
  have h0 : bits1547 (toFrame1505 b) i = finrank ℚ E * share d i * w := by
    rw [bits1547,pack1505,base,div_eq_iff (batch_pos G).ne']
    ring
  have hv := history1547 r.B s k r.F r.M r.valid r.rates (toFrame1505 b) i N hp
  have hl : ((initial r.B s k N).map (Erdos366.Phases.shift r.t)).Perm
        (list1502 G p.κ₀ p.pos (now d p c) ++ list1502 G 1 one_pos (p.old a)) :=
    r.represented path hp j (a,c)
  rw [h0,(hl.map (mark1547 i)).sum_eq,List.map_append,List.sum_append,
    labels1547,labels1547,← both268] at hv
  have card : (A i).card = Nat.card ↥(out.leaf.L i) := by
    rw [Nat.card_eq_fintype_card]
    exact Set.toFinset_card _
  rw [card]
  refine hv.trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ toll1547 E G from
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have lim : (clock r.B s N:ℝ) ≤ (N:ℝ) * stride r.B := by
    exact_mod_cast time_limit r.B s N
  exact lim.trans (mul_le_mul (Nat.cast_le.mpr hp) (stride1520 r.B hg r.caps)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.eta1547
#print axioms Erdos366.Skeleton.Neutral.zone1547
#print axioms Erdos366.Skeleton.Neutral.actual1547
