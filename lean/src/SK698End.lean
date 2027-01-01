import SK695End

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


open Matrix Erdos366.Chain MvPolynomial Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R I D L : Type} [CommRing R] [Field L] [Fintype D] [DecidableEq D]
    (v : AbsoluteValue L ℝ) (f : R →+* L)
    (b c : ℝ) (w : I → ℝ) (z : I → L) (t : L)
set_option maxHeartbeats 6100000
set_option maxRecDepth 15000

def step698 (l : Link I D) (q : (D → I) × Triple D (MvPolynomial I R)) : Prop :=
  let M := pass695 f z t q.1 q.2
  let a := w ∘ l.e
  q.1 = l.e ∧ (∀ i, v (M i i) = Real.exp (-(a i / b))) ∧
  ∀ i j,
    (i ≠ j → v (M i j) ≤ Real.exp (-((max (a i) (a j) - c)/b))) ∧
    v ((1-t) * eval₂ f z (q.2.P i j)) ≤ Real.exp (-((a i - c)/b)) ∧
    v ((1-t) * eval₂ f z (q.2.Q i j)) ≤ Real.exp (-((a i - c)/b))

variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι}
    (Z : Gauss.Zoom S) (p : FinPlace K)
local notation "f₀" => S.arena.emb.comp ι

omit [DecidableEq D] in
theorem triple698 (B : Triple D (MvPolynomial I K)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in Z.U, ∀ i k, finite695 (S.lab (Z.cold p j)).av f₀ (B.A i k) (Z.b j) δ ∧
      finite695 (S.lab (Z.cold p j)).av f₀ (B.P i k) (Z.b j) δ ∧ finite695 (S.lab (Z.cold p j)).av f₀ (B.Q i k) (Z.b j) δ :=
  eventually_all.mpr fun i => eventually_all.mpr fun k =>
    (coeff694 Z p (B.A i k) hδ).and
      ((coeff694 Z p (B.P i k) hδ).and (coeff694 Z p (B.Q i k) hδ))

variable [Fintype I] {ρ : I → ℝ} {T : Matrix D D ℂ} {φ : K →+* ℂ} {a : ℝ}
    {bs : List (Link I D)} {ps : Program I D K}

theorem sample698 {δ : ℝ} (hδ : 0 < δ) (hp : Prepared ρ T φ a bs ps) :
    ∀ᶠ j in Z.U, ∀ (c g : ℝ), 0 ≤ c → c+δ < g →
    ∀ (w : I → ℝ) (z : I → S.B) (t : S.B),
      (∀ i, (S.lab (Z.cold p j)).av (z i) = Real.exp (-(w i / Z.b j))) →
      (S.lab (Z.cold p j)).av t ≤ Real.exp (c/Z.b j) →
      (∀ i, g ≤ w i) →
      (∀ l ∈ bs, ∀ i k, l.l i < l.l k → w (l.e i) + g ≤ w (l.e k)) →
      List.Forall₂ (step698 (S.lab (Z.cold p j)).av f₀ (Z.b j) (c+δ) w z t) bs ps := by
  induction bs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ => .nil
    | cons => exact False.elim hp
  | cons l bs ih =>
    rcases ps with _ | ⟨⟨e,B⟩,ps⟩
    · exact False.elim hp
    obtain ⟨rfl,hL,_,hP⟩ := hp
    filter_upwards [triple698 Z p B hδ,ih hP] with j hB hj
    intro c g hc hg w z t hz ht hw hs
    have hg₀ : 0 ≤ g := (add_nonneg hc hδ.le).trans hg.le
    have hl := hs l List.mem_cons_self
    have ho (k i : D) (hi : l.l k ≤ l.l i) : w (l.e k) ≤ w (l.e i) := by
      rcases hi.eq_or_lt with he|he
      · rw [l.hi he]
      · exact (le_add_of_nonneg_right hg₀).trans (hl k i he)
    have hu := (S.lab (Z.cold p j)).ultra
    have hb := Z.b_pos_real j
    refine .cons ⟨rfl,?_⟩ (hj c g hc hg w z t hz ht hw
      (fun x hx => hs x (List.mem_cons_of_mem l hx)))
    exact entries695 (S.lab (Z.cold p j)).av hu f₀ hb w z hz t (factor695 (S.lab (Z.cold p j)).av t hb hc ht hu)
      l B hL (fun i => hg₀.trans (hw i)) ho hg (fun i => hw (l.e i)) hl hB

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step698
#print axioms Erdos366.Skeleton.Neutral.triple698
#print axioms Erdos366.Skeleton.Neutral.sample698
