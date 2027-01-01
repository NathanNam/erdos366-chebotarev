import SK1493Select
import SK1495Plan
import SK1497End
import SK1515End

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


open Global366.GainLink.Packet

def candidateUpper1529 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (cap : ℝ)
    (q : ∀ G : ℕ, Fin (G^2) → Readings E (Alphabet d) G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ j : Fin (G^2),
    ∀ M : Rows d, Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^4)) →
      ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        discrepancy d (q G j) sys p₀ pr M h ≤ ε

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

structure Move1493Wide (G : ℕ) (cap : ℝ) where
  j : Fin (G^2)
  M : Rows d
  h : Fin (Count d) → ℝ
  basis : Function.Bijective M.mulVec
  size : boundedEntries M (Real.exp ((G:ℝ)^4))
  order : Antitone h
  range : ∀ i, 0 ≤ h i ∧ h i ≤ cap

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ)

abbrev Offers1493Wide (G : ℕ) :=
  List (Move1493Wide d G cap) → Fin (G^2) → Factors1493 d pr G

variable (Q : Offers1493Wide d pr cap G)

def pathValue1493Wide (root : ℝ) : List (Move1493Wide d G cap) → ℝ
  | [] => root
  | i :: s => score1493 d sys p₀ pr (Q s i.j) i.M i.h

def chain1493Wide (lo hi e : ℝ) : Prop :=
  (∀ s, List.length s = G → pathValue1493Wide d sys p₀ pr cap Q lo s ≤ hi) ∧
  ∀ s, List.length s < G → ∀ j,
    pathValue1493Wide d sys p₀ pr cap Q lo s ≤ basal1493 d sys p₀ pr (Q s j) + e

omit [IsGalois ℚ E] in
theorem selectLevel1493Wide (hg : 0 < G) {lo hi e : ℝ}
    (hc : chain1493Wide d sys p₀ pr cap Q lo hi e) :
    ∃ s : List (Move1493Wide d G cap), s.length < G ∧
      ∀ j (M : Rows d), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^4)) →
      ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        discrepancy d (XZ d (Q s j).p) sys p₀ pr M h ≤ (hi-lo)/G + e := by
  obtain ⟨s,hs,ht⟩ := halt1493 (pathValue1493Wide d sys p₀ pr cap Q lo)
    (fun s i => basal1493 d sys p₀ pr (Q s i.j)) G hg lo hi e le_rfl
    hc.1 (fun s h i => hc.2 s h i.j)
  refine ⟨s,hs,?_⟩
  intro j M hm hb h ho hr
  rw [difference1493 d sys p₀ pr (Q s j) M h hm (fun i => (hr i).1),sub_le_iff_le_add,add_comm ((hi-lo)/(G:ℝ) + e)]
  exact ht ⟨j,M,h,hm,hb,ho,hr⟩

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Q : ∀ G, Offers1493Wide d pr cap G)

omit [IsGalois ℚ E] in
theorem selected1493Wide {lo hi e : ℕ → ℝ}
    (hc : ∀ᶠ G in atTop, chain1493Wide d sys p₀ pr cap (Q G) (lo G) (hi G) (e G))
    (ht : Tendsto (fun G => (hi G-lo G)/(G:ℝ) + e G) atTop (𝓝 0)) :
    ∃ s : ∀ G : ℕ, List (Move1493Wide d G cap), (∀ G, 0 < G → (s G).length < G) ∧
      candidateUpper1529 d sys p₀ pr cap (fun G j => XZ d (Q G (s G) j).p) := by
  let good := fun G => 0 < G ∧ chain1493Wide d sys p₀ pr cap (Q G) (lo G) (hi G) (e G)
  have pick (G : ℕ) : ∃ s : List (Move1493Wide d G cap), (0 < G → s.length < G) ∧
      (good G → ∀ j (M : Rows d), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^4)) →
      ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        discrepancy d (XZ d (Q G s j).p) sys p₀ pr M h ≤ (hi G-lo G)/(G:ℝ) + e G) := by
    by_cases hg : good G
    · obtain ⟨s,h,h'⟩ := selectLevel1493Wide d sys p₀ pr cap (Q G) hg.1 hg.2
      exact ⟨s,fun _ => h, fun _ => h'⟩
    exact ⟨[],fun hp => hp,fun h => (hg h).elim⟩
  choose s hs hq using pick
  refine ⟨s,hs,?_⟩
  intro ε hε
  filter_upwards [hc,eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hε)]
    with G h hp he j M hm hb t ho hr
  exact (hq G ⟨hp,h⟩ j M hm hb t ho hr).trans he.le

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    (Q : Offers1493Wide d pr cap G)

def fit1495Wide : Prop :=
  ∀ (i : Move1493Wide d G cap) (t : List (Move1493Wide d G cap)),
    (i::t).length < G → ∀ j : Fin (G^2),
    rotated1493 d p₀ pr (Q t i.j) (Q (i::t) j) i.M i.h ∧
    priced1495 d sys pr (Q t i.j) (Q (i::t) j) i.M i.h lab C D m s k

omit [IsGalois ℚ E] in
theorem transition1495Wide (repr : Erdos366.PacketCosts.Represents sys lab) (hc : 0 < C) :
    ∀ᶠ G : ℕ in atTop, ∀ Q : Offers1493Wide d pr cap G,
    fit1495Wide d sys p₀ pr cap lab C D m s k Q →
    ∀ (i : Move1493Wide d G cap) (t : List (Move1493Wide d G cap)),
      (i::t).length < G → ∀ j : Fin (G^2),
      score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤
        basal1493 d sys p₀ pr (Q (i::t) j) + error1493 d G := by
  filter_upwards [basalCost1495 d sys pr lab C D m s k repr hc,
    eventually_gt_atTop 0] with G hG hg F hf i t ht j
  obtain ⟨hr,hx⟩ := hf i t ht j
  let b := net1493 d sys p₀ pr (F (i::t) j) (reserveRows187 d) 0
  have he : prefixMean G (fun l => b l + error1493 d G) =
      basal1493 d sys p₀ pr (F (i::t) j) + error1493 d G :=
    (levelMeanAdd187 G b (fun _ => error1493 d G)).trans
      (congrArg (prefixMean G b + ·) (levelMeanConst187 hg _))
  refine le_trans ?_ he.le
  apply levelMeanMono187
  intro l
  dsimp only [b,net1493]
  rw [rotate1493 d p₀ pr _ _ i.M i.h hr (l.val+1)]
  exact (sub_le_sub (hG _ _ _ _ hx l) le_rfl).trans_eq (by rw [add_sub_right_comm]; rfl)

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) {cap : ℝ}
  (t : List (Move1493Wide d G cap))

def levels1497Wide (i : Fin (G-1)) : Alphabet d → ℝ :=
  past1497 0 (fun x : Move1493Wide d G cap => x.h ∘ (reserveOrder187 d).symm) t i.val

def prices1497Wide (i : Fin (G-1)) : Alphabet d → ℝ :=
  past1497 (untouched1493 (G:=G) d p₀)
    (fun x : Move1493Wide d G cap => selectedWidth187 d p₀ G x.M ∘ (reserveOrder187 d).symm) t i.val

omit [IsGalois ℚ E] in
theorem levelsRange1497Wide (hp : 0 < cap) (i : Fin (G-1)) (j : Alphabet d) :
    0 ≤ levels1497Wide d t i j ∧ levels1497Wide d t i j ≤ cap := by
  unfold levels1497Wide
  rcases pastCases1497 (0 : Alphabet d → ℝ)
    (fun x : Move1493Wide d G cap => x.h ∘ (reserveOrder187 d).symm) t i.val with h | ⟨x,h⟩
  · rw [h]
    exact ⟨le_rfl,hp.le⟩
  · rw [h]
    exact x.range _

omit [IsGalois ℚ E] in
theorem pricesSum1497Wide (i : Fin (G-1)) :
    ∑ j, prices1497Wide d p₀ t i j =
      -(Module.finrank ℚ E : ℝ) * reserveDepth d p₀ G * (zone1497 d).card := by
  rw [size1497]
  unfold prices1497Wide
  rcases pastCases1497 (untouched1493 (G:=G) d p₀)
    (fun x : Move1493Wide d G cap => selectedWidth187 d p₀ G x.M ∘ (reserveOrder187 d).symm) t i.val
      with h | ⟨x,h⟩
  · rw [h,← sumUntouched1493]
    exact fixed212 d p₀ G _ (reserveBij187 d)
  · rw [h]
    exact ((reserveOrder187 d).symm.sum_comp
      (selectedWidth187 d p₀ G x.M)).trans (fixed212 d p₀ G x.M x.basis)

structure Array1497Wide (W : ℝ) where
  p : Plan d G
  word : Fin p.A ≃ (Fin (G-1) → Alphabet d)
  width : ∀ a, p.width a = W + ∑ i, if word a i ∈ zone1497 d then -reserveDepth d p₀ G else 0
  top : ∀ a, p.floor a = (G:ℝ)^6 + ∑ i, levels1497Wide d t i (word a i)

variable {W : ℝ}

def asFactors1497Wide (a : Array1497Wide d p₀ t W) : Factors1493 d pr G where
  p := a.p
  width l := commonWidth187 E pr l a.word W (prices1497Wide d p₀ t)
  total l := factorFee187 (XZ d a.p) pr l a.word W (reserveDepth d p₀ G)
    (zone1497 d) _ a.width (pricesSum1497Wide d p₀ t)

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) {cap : ℝ}
  (t : List (Move1493Wide d G cap))

def install1497Wide (W : ℝ) (p : Plan d G)
    (word : Fin p.A ≃ (Fin (G-1) → Alphabet d)) : Array1497Wide d p₀ t W where
  p := { p with
    width := fun a => W + ∑ i, if word a i ∈ zone1497 d then -reserveDepth d p₀ G else 0
    floor := fun a => (G:ℝ)^6 + ∑ i, levels1497Wide d t i (word a i) }
  word := word
  width _ := rfl
  top _ := rfl

variable {W : ℝ} (u : Array1497Wide d p₀ t W)

omit [IsGalois ℚ E] in
theorem rangeWidth1497Wide (a : Fin u.p.A) :
    |u.p.width a - W| ≤ (G:ℝ) * |reserveDepth d p₀ G| := by
  rw [u.width,add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g:=fun _ => |reserveDepth d p₀ G|) ?_).trans ?_
  · intro i _
    split
    · exact (abs_neg _).le
    · simp
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le G 1)) (abs_nonneg _)

omit [IsGalois ℚ E] in
theorem rangeFloor1497Wide (hp : 0 < cap) (a : Fin u.p.A) :
    |u.p.floor a - (G:ℝ)^6| ≤ cap * G := by
  rw [u.top,add_sub_cancel_left]
  have h (i : Fin (G-1)) := levelsRange1497Wide d t hp i (u.word a i)
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (h i).1)]
  refine (Finset.sum_le_sum fun i _ => (h i).2).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm cap]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le G 1)) hp.le

def bands1497Wide (sys : WindowPrice.System E) (M : Rows d) (h : Fin (Count d) → ℝ)
    (B R e : ℝ) : Prop :=
  let z : Fin u.p.A × Fin (Count d) → ℝ := fun i => u.p.floor i.1 + h i.2
  ∀ l : Fin (G^40), let w := tariff1493 d u.p p₀ M ((asFactors1497Wide d p₀ pr t u).width (l.val+1))
    (∀ i, w i ≤ B) ∧ edges203 G cap R e z
      (value228 (XZ d u.p) sys pr (l.val+1) M (debit228 d u.p id sys pr (l.val+1))) w 0

omit [IsGalois ℚ E] in
theorem liftBands1497Wide (sys : WindowPrice.System E) (M : Rows d) (h : Fin (Count d) → ℝ)
    {B R e : ℝ} (hg : 0 < G) (hp : 0 < cap) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ cap)
    (hb : bands1497Wide d p₀ pr t u sys M h B R e) :
    endData1493 d sys p₀ pr (asFactors1497Wide d p₀ pr t u) M h cap B R e := by
  obtain ⟨K,f,v,o,hk,hv,hz⟩ := expand1497 hg u.word (reserveOrder187 d)
    ((G:ℝ)^6) cap (levels1497Wide d t) h (levelsRange1497Wide d t hp) hh
  refine ⟨⟨K,f,v,o,(G:ℝ)^6,hk,hv,?_⟩,hb⟩
  intro z
  exact (congrArg (· + h z.2) (u.top z.1)).trans (hz z)

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) {cap : ℝ}
  (t : List (Move1493Wide d G cap))

omit [IsGalois ℚ E] in
theorem stepRotation1497Wide (x : Move1493Wide d G cap) (hx : (x::t).length < G) {W : ℝ}
    (a : Array1497Wide d p₀ t W) (b : Array1497Wide d p₀ (x::t) W) :
    rotated1493 d p₀ pr (asFactors1497Wide d p₀ pr t a) (asFactors1497Wide d p₀ pr (x::t) b)
      x.M x.h := by
  let j : Fin (G-1) := ⟨t.length,by simp only [List.length_cons] at hx; omega⟩
  obtain ⟨e,he⟩ := swap1497 b.word a.word j
  let o := (reserveOrder187 d).symm
  obtain ⟨hz,hn,hc⟩ := pastInsert1497 (0 : Alphabet d → ℝ)
    (fun m : Move1493Wide d G cap => m.h ∘ o) t x
  obtain ⟨hw,hm,hp⟩ := pastInsert1497 (untouched1493 (G:=G) d p₀)
    (fun m : Move1493Wide d G cap => selectedWidth187 d p₀ G m.M ∘ o) t x
  refine ⟨e.trans (Equiv.prodCongr (Equiv.refl _) o),?_,?_⟩
  · intro z
    have ht := he (levels1497Wide d (x::t)) (levels1497Wide d t) 0 (x.h ∘ o)
      hn hz (fun i hi => hc i.val (fun h => hi (Fin.ext h))) z
    simp only [Pi.zero_apply,add_zero,Function.comp_apply] at ht
    change b.p.floor z.1 = a.p.floor (e z).1 + x.h (o (e z).2)
    erw [b.top z.1,a.top (e z).1,add_assoc,ht]
  · intro l z
    have ht := he (prices1497Wide d p₀ (x::t)) (prices1497Wide d p₀ t)
      (untouched1493 (G:=G) d p₀) (selectedWidth187 d p₀ G x.M ∘ o)
      hm hw (fun i hi => hp i.val (fun h => hi (Fin.ext h))) z
    change commonWidth187 E pr l b.word W (prices1497Wide d p₀ (x::t)) z.1 +
        untouched1493 (G:=G) d p₀ z.2 =
      commonWidth187 E pr l a.word W (prices1497Wide d p₀ t) (e z).1 +
        selectedWidth187 d p₀ G x.M (o (e z).2)
    unfold commonWidth187
    rw [add_assoc,add_assoc,ht]
    rfl

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    {W : ℝ}

abbrev Schedule1497Wide (G : ℕ) (W : ℝ) :=
  ∀ t : List (Move1493Wide d G cap), Fin (G^2) → Array1497Wide d p₀ t W

variable (A : Schedule1497Wide d p₀ cap G W)

def offers1497Wide : Offers1493Wide d pr cap G :=
  fun t j => asFactors1497Wide d p₀ pr t (A t j)

def ends1493Wide (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Q : Offers1493Wide d pr cap G) (H W R e : ℝ) : Prop :=
  (∀ j, endData1493 d sys p₀ pr (Q [] j) (reserveRows187 d) 0 H W R e) ∧
    ∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
      endData1493 d sys p₀ pr (Q t i.j) i.M i.h H W R e

def terminal1497Wide (B R e : ℝ) : Prop :=
  (∀ j, bands1497Wide d p₀ pr [] (A [] j) sys (reserveRows187 d) 0 B R e) ∧
    ∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
      bands1497Wide d p₀ pr t (A t i.j) sys i.M i.h B R e

def stepBills1497Wide : Prop :=
  ∀ (i : Move1493Wide d G cap) (t : List (Move1493Wide d G cap)),
    (i::t).length < G → ∀ j : Fin (G^2),
    priced1495 d sys pr (asFactors1497Wide d p₀ pr t (A t i.j))
      (asFactors1497Wide d p₀ pr (i::t) (A (i::t) j)) i.M i.h lab C D m s k

omit [IsGalois ℚ E] in
theorem endpoints1497Wide {B R e : ℝ} (hg : 0 < G) (hp : 0 < cap)
    (h : terminal1497Wide d sys p₀ pr cap A B R e) :
    ends1493Wide d sys p₀ pr cap (offers1497Wide d p₀ pr cap A) cap B R e :=
  ⟨fun j => liftBands1497Wide d p₀ pr [] (A [] j) sys _ 0 hg hp (fun _ => ⟨le_rfl,hp.le⟩) (h.1 j),
   fun i t ht => liftBands1497Wide d p₀ pr t (A t i.j) sys _ _ hg hp i.range (h.2 i t ht)⟩

omit [IsGalois ℚ E] in
theorem installations1497Wide
    (h : stepBills1497Wide d sys p₀ pr cap lab C D m s k A) :
    fit1495Wide d sys p₀ pr cap lab C D m s k (offers1497Wide d p₀ pr cap A) := by
  intro i t ht j
  exact ⟨stepRotation1497Wide d p₀ pr t i ht (A t i.j) (A (i::t) j),h i t ht j⟩

end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.candidateUpper1529
#print axioms Erdos366.Skeleton.Neutral.Move1493Wide
#print axioms Erdos366.Skeleton.Neutral.Offers1493Wide
#print axioms Erdos366.Skeleton.Neutral.pathValue1493Wide
#print axioms Erdos366.Skeleton.Neutral.chain1493Wide
#print axioms Erdos366.Skeleton.Neutral.selectLevel1493Wide
#print axioms Erdos366.Skeleton.Neutral.selected1493Wide
#print axioms Erdos366.Skeleton.Neutral.fit1495Wide
#print axioms Erdos366.Skeleton.Neutral.transition1495Wide
#print axioms Erdos366.Skeleton.Neutral.levels1497Wide
#print axioms Erdos366.Skeleton.Neutral.prices1497Wide
#print axioms Erdos366.Skeleton.Neutral.levelsRange1497Wide
#print axioms Erdos366.Skeleton.Neutral.pricesSum1497Wide
#print axioms Erdos366.Skeleton.Neutral.Array1497Wide
#print axioms Erdos366.Skeleton.Neutral.asFactors1497Wide
#print axioms Erdos366.Skeleton.Neutral.install1497Wide
#print axioms Erdos366.Skeleton.Neutral.rangeWidth1497Wide
#print axioms Erdos366.Skeleton.Neutral.rangeFloor1497Wide
#print axioms Erdos366.Skeleton.Neutral.bands1497Wide
#print axioms Erdos366.Skeleton.Neutral.liftBands1497Wide
#print axioms Erdos366.Skeleton.Neutral.stepRotation1497Wide
#print axioms Erdos366.Skeleton.Neutral.Schedule1497Wide
#print axioms Erdos366.Skeleton.Neutral.offers1497Wide
#print axioms Erdos366.Skeleton.Neutral.ends1493Wide
#print axioms Erdos366.Skeleton.Neutral.terminal1497Wide
#print axioms Erdos366.Skeleton.Neutral.stepBills1497Wide
#print axioms Erdos366.Skeleton.Neutral.endpoints1497Wide
#print axioms Erdos366.Skeleton.Neutral.installations1497Wide
