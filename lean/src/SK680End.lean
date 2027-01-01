import SK666End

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


open Erdos366.Sim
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

variable [CharZero F] [IsAlgClosed F] [Fintype J]
open Erdos366.Chain
local notation "q₀" => (fun _ : Fin bs.length => (0:Fin 1))
local notation "c₀" => (fun (_ : D) (_ : Fin (bs.length+1)) => (0:Fin 4))

omit [CharZero F] [IsAlgClosed F] [Fintype J] in
theorem plain680 :
    shell659 P b (1:F) 1 q₀ c₀ τ z = z := by
  funext o
  have h (k : Var (P.Assign b) P.Term) : rotate659 P b (1:F) 1 q₀ c₀ k = 1 := by
    rcases k with ⟨i,j,_|a⟩ | k
    · refine Fin.cases ?_ (fun l => ?_) j <;> simp [rotate659]
    · simp [rotate659]
    · rfl
  cases o <;> simp [shell659,lift209,h]

variable [Fintype X]

theorem bound680 (φ : K →+* ℂ)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
      (σ : L →+* ℂ) (ψ : K →+* L), σ.comp ψ = φ →
      ∀ (b H a m : ℝ) (C : D → ℝ) (R : D → Fin (bs.length+1) → ℝ)
        (T : Fin bs.length → ℝ) (t : Option (Var (P.Assign b) P.Term) → ℂ),
      (∀ o, ‖t o‖ = Real.exp (o.elim (-m) (fun l => shift384 P b C R T l -
        b*sensorF210 P b a l))) →
      ∀ x : P.Assign b, Inputs Y (rows664 P b σ t ψ H x)
        (reading664 P b σ t ψ H x (Fin.last bs.length)) bs.length := by
  obtain ⟨M,hM⟩ := Erdos366.Edge.column_upper
    (fun u : D × X => ‖φ ((P.win u.1).x u.2 : K)‖ + 1)
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro L _ _ _ σ ψ hσ b H a m C R T t ht x
  subst φ
  have hn := modulus660 P b σ t ht x
  constructor
  · intro i
    have h := tail660 P b (1:L) 1 q₀ c₀ σ t ψ H i x (core664 P hs i) (hd i)
    rw [plain680,one_pow,map_one,mul_one] at h
    rw [reading664,h,hn]
    exact le_max_left _ _
  · intro j hj i
    let k : Fin bs.length := ⟨j,hj⟩
    have h := page664 P b σ t ψ H x (1:L) 1 q₀ c₀ hs hd k i
    rw [plain680,one_pow,map_one,mul_one] at h
    change ‖rows664 P b σ t ψ H x k.val i‖ ≤ _
    rw [h,signals664,dite_eq_left k.isLt]
    refine le_trans (norm_add_le _ _) ?_
    rw [hn]
    exact (hM (i,x.1 (P.page i k.rev))).trans (le_max_right _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.plain680
#print axioms Erdos366.Skeleton.Neutral.bound680
