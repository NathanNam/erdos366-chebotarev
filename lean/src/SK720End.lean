import SK719End
import SK677End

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


open Gauss PowerPrice WindowPrice Erdos366.Chain Matrix
variable {I D : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {e : D → I} {K X J F L : Type} [Field K] [Field F] [Field L] {A : Env X}
    (P : Mux K A J D bs.length) (b : ℝ) (hb : Function.Bijective (Erdos366.Affine.label bs e))
    [CharZero F] [IsAlgClosed F] [Fintype J]
    (ι a : K →+* F) (H : ℝ)
    (σ : F →+* L) (z : Option (Var (P.Assign b) P.Term) → L)
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "ev₀" => ev331 U₀ σ z
local notation "R₀" => P.rig ι 1 H true b

def slot720 (j : Fin (bs.length+1)) (x : P.Assign b) (i : D) :=
  (P.carrier true i j x.1,x.2 ⟨i,j,P.core i⟩)

theorem direct720 (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (j : Fin (bs.length+1)) {x y : P.Assign b} (he : slot720 P b j x = slot720 P b j y)
    (i : D) : local333 P b R₀ f₀ x i j = local333 P b R₀ f₀ y i j := by
  have h : P.carrier true i j x.1 = P.carrier true i j y.1 :=
    congrArg Prod.fst (congrFun he i)
  have h' : x.2 ⟨i,j,P.core i⟩ = y.2 ⟨i,j,P.core i⟩ := congrArg Prod.snd (congrFun he i)
  have heq (o : Option (P.Piece i)) : (R₀).coeff i (j,o) x = (R₀).coeff i (j,o) y := by
    cases o with
    | none => simp only [Mux.rig,Mux.coefficient,h]
    | some k => rw [core664 P hs i k]; simp only [Mux.rig,Mux.coefficient,h']
  simp only [local333,heq]

omit [Fintype J] in
theorem dual720 (j : Fin bs.length) {x y : P.Assign b}
    (he : slot720 P b j.castSucc x = slot720 P b j.castSucc y) (i : D) :
    reverse676 P b a x j.rev.val i = reverse676 P b a y j.rev.val i := by
  have h : P.carrier true i j.castSucc x.1 = P.carrier true i j.castSucc y.1 :=
    congrArg Prod.fst (congrFun he i)
  simp [Mux.carrier] at h
  have h' : x.2 ⟨i,j.castSucc,P.core i⟩ = y.2 ⟨i,j.castSucc,P.core i⟩ :=
    congrArg Prod.snd (congrFun he i)
  rw [reverse719,reverse719,dual676,dual676,h,h']

theorem actual720 (ps : Program I D K) (B : Matrix D D K) (r : D → MvPolynomial I K)
    (x : P.Assign b) :
    let Z := ev₀ ∘ coords675 P b hb
    ev₀ ∘ raw677 P b hb ι a ι ps B r H x =
      line674 (σ.comp ι) Z (z none) (fun j => ev₀ ∘ live675 P b R₀ x j)
        (fun j => ev₀ ∘ reverse676 P b a x j) (ev₀ ∘ final675 P b R₀ x)
        ps e (B.map (σ.comp ι)) (MvPolynomial.eval₂ (σ.comp ι) Z ∘ r) := by
  intro Z
  let f := (MvPolynomial.C : F →+* aux342 P b F).comp ι
  have hf : (ev₀).comp f = σ.comp ι := by
    ext u
    simp [f,ev331]
  have ht : ev₀ (MvPolynomial.X (Sum.inl none)) = z none := by simp [ev331]
  have hr : ev₀ ∘ (MvPolynomial.eval₂ f (coords675 P b hb) ∘ r) =
      MvPolynomial.eval₂ (σ.comp ι) Z ∘ r := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,MvPolynomial.eval₂_comp_left,hf]
  have hB : (B.map f).map ev₀ = B.map (σ.comp ι) := by
    ext i j
    exact DFunLike.congr_fun hf (B i j)
  simp only [raw677]
  rw [lineMap674,hf,ht,hB,hr]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slot720
#print axioms Erdos366.Skeleton.Neutral.direct720
#print axioms Erdos366.Skeleton.Neutral.dual720
#print axioms Erdos366.Skeleton.Neutral.actual720
