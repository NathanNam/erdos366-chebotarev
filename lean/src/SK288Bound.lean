import SK282End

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


/- Adapted from OAI.NumberTheory.Beal.PowerPrice.Loss, private lemmas
   telescope, absorb, rest, sep_rest, restore and loss. Keep the input z
   explicit, as the cumulative variables need not be the rig's own vars. -/
open Gauss Degree PowerPrice Finset Asymptotic Real

theorem telescope288 {Ω Y : Type} {U : Ultrafilter Ω} [Zero Y]
    (P : (Ω → S → Y) → Asymptotic U) (f : Ω → S → Y) (g : S → Asymptotic U)
    (h : ∀ (s : S) (a b : Ω → S → Y), (∀ j, a j s = 0) → (∀ j, b j s = f j s) →
      (∀ j t, t ≠ s → b j t = a j t) → P a ≤ P b + g s) :
    P 0 - P f ≤ ∑ s, g s := by
  classical
  suffices ∀ T : Finset S, P 0 ≤ P (fun j => (T : Set S).indicator (f j)) + ∑ s ∈ T, g s by
    rw [sub_le_iff_le_add']
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp; exact le_rfl
  | insert s T hs ih =>
    rw [sum_insert hs, ← add_assoc]
    refine ih.trans (add_le_add (h _ _ _ ?_ ?_ ?_) le_rfl)
    · simp [hs]
    · simp
    · intro j t ht
      simp [Set.indicator, ht]

variable {A B : Type} [Field A] [Field B] {ι : S → Type} [∀ s, Fintype (ι s)]

section
open PowerPrice.Rig

variable {X : Type} [Finite X] (R : Rig A X ι)
  (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B)
  (s : S) (a b : S → ℕ → ℝ)

theorem absorb288 (f : X → B) :
    R.body p e z a + Body.tap _ (up 0) f = R.body p e z a := by
  rw [body, add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
  exact (show R.tap.Has 0 f from fun _ _ h => congrArg f (R.tap_zero h)).copy_le

variable [DecidableEq S]
def rest288 : Body p.lab X :=
  Body.view _ R.tap + ∑ t ∈ univ.erase s, (R.leg p e z t (a t)).atSite (up (R.top t))

theorem sep_rest288 : (rest288 R p e z s a).Sep :=
  (Body.sep_view R.separates).add_right _

theorem restore288 (h : ∀ t, t ≠ s → b t = a t)
    {H : ℝ} (ht : R.top s = H) {g : ℕ → ℝ} (hg : b s = g) :
    rest288 R p e z s a + (Leg.series _ (R.signal e z s) g).atSite (up H) = R.body p e z b := by
  rw [rest288, body, add_assoc, ← ht, ← hg,
    ← sum_erase_add _ (fun t => (R.leg p e z t (b t)).atSite _) (mem_univ s)]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  rw [h t (mem_erase.mp ht).1]

end

variable [PenaltyTheory]

theorem loss288 [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (R : ∀ j, Rig A (X j) ι)
    (I : S → Sector) (ht : ∀ j, (R j).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ j, (R j).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (e : A →+* B) (z : Ω → ∀ s, ι s → B)
    (hz : ∀ j s i, (L j).av (z j s i) < exp (-(a s / b j)))
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mk U (fun j => (R j).charge (L j).toPriceAt e (z j) 0)
     - mk U (fun j => (R j).charge (L j).toPriceAt e (z j) (charges m α (b j) ε)) ≤
       const U (ε * ∑ s, m s * lossRate α) := by
  classical
  rw [mul_sum, map_sum]
  refine telescope288 (fun f => mk U fun j => (R j).charge (L j).toPriceAt e (z j) (f j))
    (fun j => charges m α (b j) ε) _ ?_
  intro s f g hf hg hgf
  have htop' (j) : (R j).top s = H s := congrFun (htop j) s
  have h := PenaltyTheory.bound U L b hr (fun j => (R j).env)
    (fun j => rest288 (R j) (L j).toPriceAt e (z j) s (f j))
    (I s) (fun j => (R j).signal e (z j) s)
    0 (H s) (a s) (hH s) (ha s) (fun j => charges m α (b j) ε s)
    (fun x => ε * PowerPrice.G (m s * exp (-2*α)) x)
    (by rw [sub_zero, hme]; exact (G_continuousAt _ (hm s)).const_mul ε)
    (Eventually.of_forall fun j =>
      ⟨sep_rest288 ..,
       (R j).signal_typed (ht j) _ _ _,
       (R j).av_signal_lt (L j).toPriceAt e (z j) s (exp_pos _) (hz j s),
       charges_zero .., charges_mono _ _ (hb j) hε.le _,
       fun n _ k => by
         unfold charges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (expect_pen_le (mul_pos (hm s) (exp_pos _)) (hb j) k 0) hε.le⟩)
  rw [sub_zero, hme, G_limit (hm s)] at h
  refine Eq.trans_le ?_ (h.trans_eq (congrArg (· + _) ?_))
  · apply congrArg
    funext j
    rw [restore288 (R j) _ _ _ s _ _ (fun _ _ => rfl) (htop' j) (hf j)]
    rfl
  · apply congrArg
    funext j
    rw [restore288 (R j) _ _ _ s _ _ (hgf j) (htop' j) (hg j), absorb288 (R j)]
    rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.telescope288
#print axioms Erdos366.Skeleton.Neutral.absorb288
#print axioms Erdos366.Skeleton.Neutral.rest288
#print axioms Erdos366.Skeleton.Neutral.sep_rest288
#print axioms Erdos366.Skeleton.Neutral.restore288
#print axioms Erdos366.Skeleton.Neutral.loss288
