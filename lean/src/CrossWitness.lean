import CrossMass
import GridTrace
import LeafAssign
import CostPlaces

/-! Realize the cut and norm witness on one finite presentation.
For fixed marks we vary only the plan. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
variable {A : Net.System K n}
  {Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ}

theorem transfer (ha : Attains A x y c d Y)
    (q : Coord n A.S → Profile (Aut K)) (hq : q = A.raw) :
    ∃ F : ℕ → Plan x y n q A.scalars,
      (∀ l, (F l).c = c) ∧ (∀ l, (F l).d = d) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) i j,
        Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (Y τ i j)) := by
  subst q
  obtain ⟨F,hf,ht,_⟩ := ha
  exact ⟨F,fun l => (hf l).1,fun l => (hf l).2.1,ht⟩

theorem realize (ha : Attains A x y c d Y) (hq : ∀ i, grid.Step (A.raw i))
    (hf : ∀ j, grid.Step (A.scalars j)) {B : ℝ}
    (hn : ∀ τ, Inputs.idealHS2 (fun τ i j => Y τ i j) τ < B) (he : Even n) :
    ∃ (L : Type) (_ : Fintype L) (D : Inputs x y (Coord n A.S) A.S L n)
      (F : ℕ → D.Plans),
      D.mesh = grid ∧ counts D.marked = A.raw ∧ D.scalar = A.scalars ∧
      D.flag.c = c ∧ D.flag.d = d ∧
      (∀ l, (F l).c = D.flag.c) ∧ (∀ l, (F l).d = D.flag.d) ∧
      (∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (Y τ i j))) ∧
      D.Ideal (fun τ i j => Y τ i j) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, |(D.replaceFlag (F l)).defect| < ε ∧
        ∀ τ, (D.replaceFlag (F l)).HS2 τ ≤ B := by
  have hzero : ∀ i g u, u ≤ 0 → A.raw i g u = 0 := by
    intro i g u hu
    simp [Net.raw,not_lt.mpr hu]
  obtain ⟨L,fl,depth,marks,h₂,hp,hk,hm,hs⟩ := leaf_assignment grid A.raw hq hzero
  obtain ⟨F,hc,hd,ht⟩ := transfer ha _ hm
  have hp' : 1 ≤ Fintype.card (Coord n A.S) := by
    exact Fintype.card_pos_iff.mpr ⟨Sum.inl 0⟩
  let D : Inputs x y (Coord n A.S) A.S L n :=
    ⟨grid,hp',h₂,depth,hp,hk,marks,A.scalars,hs,hf,F 0⟩
  have hc' : ∀ l, (F l).c = D.flag.c := fun l => (hc l).trans (hc 0).symm
  have hd' : ∀ l, (F l).d = D.flag.d := fun l => (hd l).trans (hd 0).symm
  obtain ⟨_,_,_,hu⟩ := ha
  have hi : D.Ideal (fun τ i j => Y τ i j) := by
    apply Net.ideal (A:=A) D hm rfl
    rw [show D.flag.c = c from hc 0,show D.flag.d = d from hd 0]
    exact hu
  have hb := Inputs.factor_of_ideal (D:=D) (F:=F) hc' hd' ht hi
  refine ⟨L,fl,D,F,rfl,hm,rfl,hc 0,hd 0,hc',hd',ht,hi,fun ε hε => ?_⟩
  exact (Inputs.eventually_small he hb hε).and (Inputs.eventually_HS (D:=D) (F:=F) ht hn)

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms transfer
#print axioms realize
