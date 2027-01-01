import SK660End
import SK656End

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


variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

open Gauss PowerPrice Finset WindowPrice Erdos366.Change
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀

open Erdos366.Chain
variable [Fintype I]

theorem live664 (ρ : I → ℝ) (a a' : ℕ → D → ℂ)
    (h : ∀ j < bs.length, a j = a' j) : circuit ρ a bs = circuit ρ a' bs := by
  induction bs with
  | nil => rfl
  | cons d ds ih =>
    rw [circuit,circuit,h ds.length (by simp),ih (fun j hj => h j (by simp; omega))]

theorem state664 (ρ : I → ℝ) (L : Matrix D D ℂ) (μ : ℕ → D → ℂ)
    (y : I → ℂ) (a a' : ℕ → D → ℂ) (u : D → ℂ)
    (h : ∀ j < bs.length, a j = a' j) :
    Erdos366.Head.state ρ L bs e μ y a u = Erdos366.Head.state ρ L bs e μ y a' u := by
  have he : circuit ρ (a - μ) bs = circuit ρ (a' - μ) bs := by
    apply live664
    intro j hj
    rw [Pi.sub_apply,Pi.sub_apply,h j hj]
  rw [Erdos366.Head.state,Erdos366.Head.state,he]

variable [CharZero F] [IsAlgClosed F] [Fintype J] (ι : K →+* F)

omit [Fintype I] [Fintype J] in
theorem core664 (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (i : D) (l : P.Piece i) : l = P.core i := by
  obtain ⟨y,hy⟩ := l
  apply Subtype.ext
  change y = (P.win i).cut.J
  rw [Cut.parts_self _ (hs i), Finset.mem_singleton] at hy
  exact hy.trans (hs i).symm

def signals664 (φ : K →+* ℂ) (u : J → X) (j : ℕ) (i : D) : ℂ :=
  if h : j < bs.length then φ ((P.win i).x (u (P.page i (Fin.rev ⟨j,h⟩))) : K)
  else 0

def reading664 (H : ℝ) (x : P.Assign b) (j : Fin (bs.length+1)) (i : D) : ℂ :=
  ev331 U₀ τ z (local333 P b (P.rig ι 1 H true b) f₀ x i j)

def rows664 (H : ℝ) (x : P.Assign b) (j : ℕ) : D → ℂ :=
  if h : j < bs.length then reading664 P b τ z ι H x (Fin.rev ⟨j,h⟩).castSucc
  else 0

omit [Fintype I] in
theorem page664 (H : ℝ) (x : P.Assign b) (w η : F) (p : Fin bs.length → Fin N)
    (c : D → Fin (bs.length+1) → Fin 4)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (j : Fin bs.length) (i : D) :
    rows664 P b τ (shell659 P b w η p c τ z) ι H x j.val i =
      signals664 P (τ.comp ι) x.1 j.val i +
      unit660 P b τ z x i j.rev.castSucc * τ (η^(c i j.rev.castSucc).val) := by
  rw [rows664,dite_eq_left j.isLt,signals664,dite_eq_left j.isLt]
  exact local660 P b w η p c τ z ι H i j.rev x (core664 P hs i) (hd i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.live664
#print axioms Erdos366.Skeleton.Neutral.state664
#print axioms Erdos366.Skeleton.Neutral.core664
#print axioms Erdos366.Skeleton.Neutral.signals664
#print axioms Erdos366.Skeleton.Neutral.reading664
#print axioms Erdos366.Skeleton.Neutral.rows664
#print axioms Erdos366.Skeleton.Neutral.page664
