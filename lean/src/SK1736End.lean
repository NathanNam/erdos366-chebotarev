import SK1735End
import SK1720End
import SK1721End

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.RingGate Finset
open scoped NumberField BigOperators
set_option maxHeartbeats 1650000
set_option maxRecDepth 17500
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {I : Type} [Fintype I] (t : Readings E I G)
  (H : ℝ) (ord : I ≃ Fin (Fintype.card I))
  {m a n₀ : ℕ} (r s : ℕ) (q : Fin (G^2) → Fin n₀ → ℕ) (W : Fin (G^2) × Fin m → Band)
  (f : Fin (G^2) → Gal(E/ℚ) → Fin m → Fin a → I → ℝ)
  (w : ∀ j i, PPlace E (q j i) → I → ℝ) (s' : residueSlots1672 E (aux1680 q) → I → ℝ)
  (S : Fin (G^2) → Finset (Curve1731 Z t.env))

theorem collected1736 (hκ : 0 < κ) (hH : 0 ≤ H)
    (hq : Function.Injective (fun i : Fin (G^2) × Fin n₀ => q i.1 i.2))
    (hs' : ∀ j i v, s' (reindex1686 q E hq ⟨j,i,v⟩) = w j i v)
    (hf : ∀ j g k i c, 0 ≤ f j g k i c / (G:ℝ)^2 ∧ f j g k i c / (G:ℝ)^2 ≤ H/(2*(G:ℝ)^2))
    (hw : ∀ j i v c, 0 ≤ w j i v c / (G:ℝ)^2 ∧ w j i v c / (G:ℝ)^2 ≤ H/(2*(G:ℝ)^2))
    (recov : ∀ j, recovers1735 Z t H ord r s (q j) (fun k => W (j,k)) (f j) (w j) (S j))
    (R : Read Z.series (fun _ => t.env))
    (hR : Finset.univ.sup (fun x : Σ j, ↥(S j) => x.2.val.2 (x.2.val.1/(G:ℝ)^2)) ≤ R)
    (α : Fin t.A) (b : Fin (batch G)) (c : I) :
    let a₀ := t.floor α + H/2
    let β := H/(2*(G:ℝ)^2)
    let X := fun z => signal t α b (ident1615 E I z)
    let F := fun g (u : Fin (G^2) × Fin m) => pad1693 (fun i => f u.1 g u.2 i c / (G:ℝ)^2)
    let V := fun x => s' x c / (G:ℝ)^2
    0 ≤ a₀ → Read.tap (up a₀) (fun _ => X c) ≤ R →
      (∀ z, ord z < ord c → Read.tap (up (a₀+β)) (fun _ => X z) ≤ R) →
      (∀ g u i, F g u i ∈ Set.Icc 0 β) ∧
      (∀ x, V x ∈ Set.Icc 0 β) ∧
      (∀ x, Read.tap (up (a₀+V x)) (fun _ y => residueMap x.2.val (X c y)) ≤ R) ∧
      (∀ g u (i : Fin (max 1 a)), jet1559 t Z g (i.val+1) r s (W u) (a₀+F g u i) (X c) ≤ R) := by
  intro a₀ β X F V ha hmid hprev
  have avail (j : Fin (G^2)) : available1731 Z t.env G (S j) R := by
    intro Q hQ
    let x : Σ j, ↥(S j) := ⟨j,⟨Q,hQ⟩⟩
    exact (Finset.le_sup (f:=fun x : Σ j, ↥(S j) => x.2.val.2 (x.2.val.1/(G:ℝ)^2))
      (mem_univ x)).trans hR
  have got (j) := recov j R (avail j) α b c hmid hprev
  have hβ : 0 ≤ β := by unfold β; positivity
  have ty : t.env.Typed t.out (X c) := typed1721 t α b (ident1615 E I c)
  have jets (g : Gal(E/ℚ)) (u : Fin (G^2) × Fin m) :
      ∀ i : Fin (max 1 a), F g u i ∈ Set.Icc 0 β ∧
        jet1559 t Z g (i.val+1) r s (W u) (a₀+F g u i) (X c) ≤ R := by
    refine padded1720 Z t (X c) R g r s (W u) hκ ha hβ ty hmid
      (fun i => f u.1 g u.2 i c / (G:ℝ)^2) (fun i => ?_)
    exact ⟨hf u.1 g u.2 i c, (got u.1).1 g u.2 i⟩
  have places : ∀ x, V x ∈ Set.Icc 0 β ∧
      Read.tap (up (a₀+V x)) (fun _ y => residueMap x.2.val (X c y)) ≤ R := by
    refine indexed1720 Z t (X c) R q hq
      (fun j i v => w j i v c / (G:ℝ)^2) V ?_ ?_
    · intro j i v'
      unfold V
      rw [hs' j i v']
    · exact fun j i v' => ⟨hw j i v' c,(got j).2 i v'⟩
  exact ⟨fun g u i => (jets g u i).1,fun x => (places x).1,
    fun x => (places x).2,fun g u i => (jets g u i).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.collected1736
