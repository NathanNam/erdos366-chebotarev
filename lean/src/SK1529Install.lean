import SK1529Bills
import SK1512Shift
import SK1509End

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


section

open Global366.GainLink.Packet
open Erdos366.Paths

set_option maxHeartbeats 3400000

set_option maxRecDepth 19000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
  (x₀ : Move1493Wide d G cap)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)

def word1509Wide (z : Fin q.p.A × Alphabet d) : Fin G → Alphabet d :=
  put1509 t.length (q.word z.1) z.2

def picks1509Wide (j : Fin (G^2)) : Picks G :=
  fun z => (t.reverse[z.val]?.map Move1493Wide.j).getD j

omit [IsGalois ℚ E] in
theorem oldPicks1509Wide (j : Fin (G^2)) (z : Fin G) (hz : z.val < (x₀::t).length) :
    picks1509Wide d t x₀.j z = picks1509Wide d (x₀::t) j z := by
  simp only [List.length_cons] at hz
  unfold picks1509Wide
  rw [List.reverse_cons]
  by_cases h : z.val = t.length
  · rw [h,List.getElem?_eq_none (by simp),List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_left (by rw [List.length_reverse]; omega)]
    have h' : z.val < t.reverse.length := by rw [List.length_reverse]; omega
    rw [List.getElem?_eq_getElem h']
    rfl

omit [IsGalois ℚ E] in
theorem newPick1509Wide (j : Fin (G^2)) (z : Fin G) (hz : z.val = t.length) :
    picks1509Wide d t j z = j := by
  unfold picks1509Wide
  rw [hz,List.getElem?_eq_none (by simp)]
  rfl

omit [IsGalois ℚ E] in
theorem alignWords1509Wide (hx : (x₀::t).length < G) :
  let j := vacant1498Wide d t x₀ hx
  let J := Part1498 (Alphabet d) j
  ∀ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × J)
    (f : Fin r.p.A × Alphabet d ≃ Alphabet d × J),
    (∀ z, (e z).1 = q.word z.1 j ∧ (∀ i, (e z).2.1 i = q.word z.1 i.val) ∧ (e z).2.2 = z.2) →
    (∀ z, (f z).1 = z.2 ∧ (∀ i, (f z).2.1 i = r.word z.1 i.val) ∧ (f z).2.2 = r.word z.1 j) →
    ∀ z, word1509Wide d p₀ t q (e.symm z) = word1509Wide d p₀ (x₀::t) r (f.symm z) ∧
      word1509Wide d p₀ t q (e.symm z) ⟨(x₀::t).length,hx⟩ = z.1 := by
  intro j J e f he hf z
  have hu := he (e.symm z)
  have hv := hf (f.symm z)
  rw [e.apply_symm_apply] at hu
  rw [f.apply_symm_apply] at hv
  have h : word1509Wide d p₀ t q (e.symm z) = word1509Wide d p₀ (x₀::t) r (f.symm z) :=
    putSwap1509 j _ _ _ _
      (fun i hi => (hu.2.1 ⟨i,hi⟩).symm.trans (hv.2.1 ⟨i,hi⟩))
      (hv.2.2.symm.trans hu.2.2) (hu.1.symm.trans hv.1)
  refine ⟨h,?_⟩
  rw [h]
  exact (putHere1509 ⟨(x₀::t).length,hx⟩ _ _).trans hv.1.symm

end

section

open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily

set_option maxHeartbeats 4800000

set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile


open Erdos366.Phases Erdos366.GroupOrder Erdos366.Paths Erdos366.SingleRuns


open Global366.GainLink.Packet

variable {k e : ℕ} (B : Board L E G k e)
  (sym : Alphabet d → Fin (k+1))
  (F : Update G δ Unit tag I tree) (m : Factors B)
  (start : (Fin G → Alphabet d) → Frame G δ Unit tag I tree)
  (t : Fin (lengthOf B) → ℝ)
  (p₀ : ℕ → ℕ) {cap W : ℝ} (U : Schedule1497Wide d p₀ cap G W)
  (r : List (Move1493Wide d G cap)) (j : Fin (G^2))

def arr1509Wide (a : Fin (U r j).p.A) (b : Alphabet d) :=
  let f := word1509Wide d p₀ r (U r j) (a,b)
  fromFrame1505 (frames B (sym ∘ f) F m (start f) (r.length + 1))

def represented1509Wide : Prop :=
  ∀ (r : List (Move1493Wide d G cap)), r.length < G → ∀ j : Fin (G^2),
    let p := (U r j).p
    ∀ z : Fin p.A × Alphabet d,
      let f := word1509Wide d p₀ r (U r j) z
      ((initial B (sym ∘ f) (picks1509Wide d r j) (r.length+1)).map
        (Erdos366.Phases.shift t)).Perm
        (list1502 G p.κ₀ p.pos (now d p z.2) ++ list1502 G 1 one_pos (p.old z.1))

variable (supply : Supply B) (pr : Finset Nat.Primes) {C V : ℝ} {w u power : ℕ}

omit [IsGalois ℚ E] in
theorem alignedPath1509Wide (valid : ∀ b p, Added b p (F b p))
    (H : Conditions B t C V w tag tree (share d)) (M : Rates B supply t m)
    (init : ∀ z, Sized V (start z)) (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (steps : stride B ≤ G^power)
    (off : ∀ c, supply.p c ∉ support1501 pr ∧ ∀ b, supply.q c b ∉ support1501 pr)
    (hmarkers : represented1509Wide d B sym t p₀ U)
    (x₀ : Move1493Wide d G cap) (hx : (x₀::r).length < G) :
    aligned1507Wide d p₀ r x₀ (U r x₀.j) (U (x₀::r) j)
      (arr1509Wide d B sym F m start p₀ U r x₀.j)
      (arr1509Wide d B sym F m start p₀ U (x₀::r) j) pr C w u power hx := by
  intro e₀ f₀ he hf i
  let J := Part1498 (Alphabet d) (vacant1498Wide d r x₀ hx)
  let q := U r x₀.j
  let r' := U (x₀::r) j
  let a : Fin G := ⟨(x₀::r).length,hx⟩
  let pick := picks1509Wide d (x₀::r) j
  let word := fun z : J => word1509Wide d p₀ r q (e₀.symm (i,z))
  let signs := fun z : J => sym ∘ word z
  have match₀ (z : J) := alignWords1509Wide d p₀ r x₀ q r' hx e₀ f₀ he hf (i,z)
  have same (z : J) : signs z a = sym i := congrArg sym (match₀ z).2
  obtain ⟨h⟩ := pathWalk1508 d B signs pick F m (fun z => start (word z)) a t
    supply pr valid H M (fun z => init (word z)) lim steps off (sym i) same
  refine ⟨{ h with
    start := h.start
    finish := ?_
    origin := ?_
    result := ?_ }⟩
  · rw [h.finish]
    funext z
    change fromFrame1505 (frames B (sym ∘ word z) F m (start (word z)) (a.val+1)) = _
    rw [show word z = _ from (match₀ z).1]
    rfl
  · intro z
    refine (h.origin z).trans ?_
    unfold atList1508
    have hpick : initial B (signs z) pick a.val =
        initial B (signs z) (picks1509Wide d r x₀.j) a.val :=
      prefix_lists B (signs z) pick (signs z) _ _ (fun l hl =>
        ⟨rfl,Or.inr (oldPicks1509Wide d r x₀ j l hl).symm⟩)
    rw [hpick]
    exact hmarkers r (by simp only [List.length_cons] at hx; omega) x₀.j (e₀.symm (i,z))
  · intro z
    refine (h.result z).trans ?_
    unfold atList1508
    dsimp only [signs]
    rw [show word z = _ from (match₀ z).1]
    exact hmarkers (x₀::r) hx j (f₀.symm (i,z))

end

section

open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily

set_option maxHeartbeats 4800000

set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile


open Erdos366.Phases Erdos366.GroupOrder Erdos366.Paths Erdos366.SingleRuns


open Global366.GainLink.Packet

variable {k e : ℕ} (B : Board L E G k e)
  (sym : Alphabet d → Fin (k+1))
  (F : Update G δ Unit tag I tree) (m : Factors B)
  (start : (Fin G → Alphabet d) → Frame G δ Unit tag I tree)
  (t : Fin (lengthOf B) → ℝ)
  (p₀ : ℕ → ℕ) {cap W : ℝ} (U : Schedule1497Wide d p₀ cap G W)
  (r : List (Move1493Wide d G cap)) (j : Fin (G^2))

variable (supply : Supply B) (pr : Finset Nat.Primes) {C V : ℝ} {w u power : ℕ}

omit [IsGalois ℚ E] in
theorem installation1509Wide {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (valid : ∀ b p, Added b p (F b p))
    (H : Conditions B t C V w tag tree (share d)) (M : Rates B supply t m)
    (init : ∀ z, Sized V (start z)) (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (steps : stride B ≤ G^power)
    (off : ∀ c, supply.p c ∉ support1501 pr ∧ ∀ b, supply.q c b ∉ support1501 pr)
    (hmarkers : represented1509Wide d B sym t p₀ U) :
    stepBills1497Wide d sys p₀ pr cap Z C D w u power
      (primed1507Wide d p₀ U (arr1509Wide d B sym F m start p₀ U)) := by
  apply steps1507Wide d p₀ U _ pr C w u power repr ready ht lab hd centered hp hG
  intro i l hx j
  exact alignedPath1509Wide d B sym F m start t p₀ U l j supply pr
    valid H M init lim steps off hmarkers i hx

end

section

open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet

set_option maxHeartbeats 3900000

set_option maxRecDepth 13500

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
  (t : Fin (lengthOf B) → ℝ) (p₀ : ℕ → ℕ) {cap W C : ℝ}
  (r : List (Move1493Wide d G cap)) (j : Fin (G^2)) (q : Array1497Wide d p₀ r W)
  (current : ↥d.positiveMass → Labels E L)

def baseline1512Wide (a : Fin q.p.A) : Signs G k :=
  put1509 r.length (sym ∘ q.word a) 0

omit [IsGalois ℚ E] in
theorem before1512Wide (hr : r.length < G) (z : Fin q.p.A × Alphabet d) :
    initial B (sym ∘ word1509Wide d p₀ r q z) (picks1509Wide d r j) r.length =
      initial B (baseline1512Wide d sym p₀ r q z.1) (picks1509Wide d r j) r.length := by
  apply prefix_lists
  intro i hi
  refine ⟨?_,Or.inr rfl⟩
  have hm : i.val < G-1 := by omega
  simp only [Function.comp_apply,word1509Wide,baseline1512Wide,put1509,hi,ite_true,dite_eq_left hm]

def prior1512Wide (hr : r.length < G) (a : Fin q.p.A) :=
  (oldRaw1511 B ⟨r.length,hr⟩ (baseline1512Wide d sym p₀ r q a) (picks1509Wide d r j)).map
    (Erdos366.Phases.shift t)

omit [IsGalois ℚ E] in
theorem preceding1512Wide (hc : 1 ≤ C) (cap₀ : Caps B C) (nd : distinct1511 B)
    (gap : ∀ i j, i < j → t i + 4*(G:ℝ) < t j) :
    ∃ old : Fin q.p.A → Labels E L,
      ∀ (hr : r.length < G) (a : Fin q.p.A),
        (prior1512Wide d B sym t p₀ r j q hr a).Perm (list1502 G 1 one_pos (old a)) := by
  by_cases hr : r.length < G
  · have h (a : Fin q.p.A) := oldLabels1511 B ⟨r.length,hr⟩
      (baseline1512Wide d sym p₀ r q a) (picks1509Wide d r j) t hc cap₀ nd gap
    choose f hf using h
    exact ⟨f,fun _ => hf⟩
  · exact ⟨fun _ => ∅,fun h => (hr h).elim⟩

end

section

open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet

set_option maxHeartbeats 3900000

set_option maxRecDepth 13500

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
  (t : Fin (lengthOf B) → ℝ) (p₀ : ℕ → ℕ) {cap W C : ℝ}
  (r : List (Move1493Wide d G cap)) (j : Fin (G^2)) (q : Array1497Wide d p₀ r W)
  (current : ↥d.positiveMass → Labels E L)

variable (θ : ℝ)

def amplitudeAt1512Wide :=
  if hr : r.length < G then Real.exp (t (site1512 B j ⟨r.length,hr⟩) + θ) else 1

omit [IsGalois ℚ E] in
theorem positiveAt1512Wide : 0 < amplitudeAt1512Wide d B t r j θ := by
  unfold amplitudeAt1512Wide
  split <;> positivity

def coveredAt1512Wide (old : Fin q.p.A → Labels E L) : Array1497Wide d p₀ r W where
  p := { q.p with
    κ₀ := amplitudeAt1512Wide d B t r j θ
    pos := positiveAt1512Wide d B t r j θ
    current := current
    old := old }
  word := q.word
  width := q.width
  top := q.top

omit [IsGalois ℚ E] in
theorem combinedAt1512Wide (h : translated1512 d B sym current θ)
    (old : Fin q.p.A → Labels E L) (hr : r.length < G)
    (ho : ∀ a, (prior1512Wide d B sym t p₀ r j q hr a).Perm (list1502 G 1 one_pos (old a)))
    (z : Fin q.p.A × Alphabet d) :
    let v := word1509Wide d p₀ r q z
    ((initial B (sym ∘ v) (picks1509Wide d r j) (r.length+1)).map (Erdos366.Phases.shift t)).Perm
      (list1502 G (amplitudeAt1512Wide d B t r j θ) (positiveAt1512Wide d B t r j θ) (now1512 d current z.2) ++
       list1502 G 1 one_pos (old z.1)) := by
  intro v
  let a : Fin G := ⟨r.length,hr⟩
  let picks := picks1509Wide d r j
  have hx : (sym ∘ v) a = sym z.2 := congrArg sym (putHere1509 a (q.word z.1) z.2)
  have hj : picks a = j := newPick1509Wide d r j a rfl
  have hh := (install1510 B a (sym ∘ v) picks).map (Erdos366.Phases.shift t)
  rw [hx,hj,List.map_append] at hh
  refine hh.trans (List.Perm.append ?_ ?_)
  · have eq : (⟨amplitudeAt1512Wide d B t r j θ, positiveAt1512Wide d B t r j θ⟩ : {x : ℝ // 0 < x}) =
        ⟨Real.exp (t (site1512 B j a) + θ), Real.exp_pos _⟩ := by
      apply Subtype.ext
      simp only [amplitudeAt1512Wide,dite_eq_left hr,a]
    have ex := congrArg (fun y : {x : ℝ // 0 < x} =>
      list1502 G y.val y.property (now1512 d current z.2)) eq
    exact (presentAt1512 d B sym t j current θ h a z.2).trans (List.Perm.of_eq ex.symm)
  · have eq : initial B (sym ∘ v) picks a.val =
        initial B (baseline1512Wide d sym p₀ r q z.1) picks a.val :=
      before1512Wide d B sym p₀ r j q hr z
    rw [eq]
    exact ho z.1

omit [IsGalois ℚ E] in
theorem markersAt1512Wide (U : Schedule1497Wide d p₀ cap G W)
    (hc : 1 ≤ C) (cap₀ : Caps B C) (nd : distinct1511 B)
    (gap : ∀ i j, i < j → t i + 4*(G:ℝ) < t j) (h : translated1512 d B sym current θ) :
    ∃ old : ∀ r j, Fin (U r j).p.A → Labels E L,
      represented1509Wide d B sym t p₀ (fun r j =>
        coveredAt1512Wide d B t p₀ r j (U r j) current θ (old r j)) := by
  have h₀ (l : List (Move1493Wide d G cap)) (i : Fin (G^2)) :=
    preceding1512Wide d B sym t p₀ l i (U l i) hc cap₀ nd gap
  choose old ho using h₀
  refine ⟨old,?_⟩
  intro l hl i p z
  exact combinedAt1512Wide d B sym t p₀ l i (U l i) current θ h (old l i) hl (ho l i hl) z

end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.word1509Wide
#print axioms Erdos366.Skeleton.Neutral.picks1509Wide
#print axioms Erdos366.Skeleton.Neutral.oldPicks1509Wide
#print axioms Erdos366.Skeleton.Neutral.newPick1509Wide
#print axioms Erdos366.Skeleton.Neutral.alignWords1509Wide
#print axioms Erdos366.Skeleton.Neutral.arr1509Wide
#print axioms Erdos366.Skeleton.Neutral.represented1509Wide
#print axioms Erdos366.Skeleton.Neutral.alignedPath1509Wide
#print axioms Erdos366.Skeleton.Neutral.installation1509Wide
#print axioms Erdos366.Skeleton.Neutral.baseline1512Wide
#print axioms Erdos366.Skeleton.Neutral.before1512Wide
#print axioms Erdos366.Skeleton.Neutral.prior1512Wide
#print axioms Erdos366.Skeleton.Neutral.preceding1512Wide
#print axioms Erdos366.Skeleton.Neutral.amplitudeAt1512Wide
#print axioms Erdos366.Skeleton.Neutral.positiveAt1512Wide
#print axioms Erdos366.Skeleton.Neutral.coveredAt1512Wide
#print axioms Erdos366.Skeleton.Neutral.combinedAt1512Wide
#print axioms Erdos366.Skeleton.Neutral.markersAt1512Wide
