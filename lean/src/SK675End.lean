import SK674End
import SK666End
import SK342End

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

open Gauss PowerPrice WindowPrice Erdos366.Chain
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (R : Rig F (P.Assign b) P.Term)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)

def coords675 : I → V₀ :=
  assemble662 hb (fun i => edge333 P b f₀ i 0) (fun j i => edge333 P b f₀ i j.succ)

def live675 (x : P.Assign b) (j : ℕ) (i : D) : V₀ :=
  if h : j < bs.length then local333 P b R f₀ x i (Fin.rev ⟨j,h⟩).castSucc else 0

def final675 (x : P.Assign b) (i : D) : V₀ :=
  local333 P b R f₀ x i (Fin.last bs.length)

theorem rev675 (x : P.Assign b) (j : Fin bs.length) (i : D) :
    live675 P b R x j.rev.val i = local333 P b R f₀ x i j.castSucc := by
  rw [live675,dite_eq_left j.rev.isLt]
  change local333 P b R f₀ x i j.rev.rev.castSucc = _
  rw [Fin.rev_rev]

variable {L : Type} [CommRing L]

theorem labels675 (ps : Program I D L) (hp : ps.map Prod.fst = bs.map Link.e)
    (j : Fin bs.length) (i : D) :
    have hl : ps.length = bs.length := by simpa using congrArg List.length hp
    coords675 (F:=F) P b hb ((ps[j.val]'(by rw [hl];exact j.isLt)).1 i) =
      edge333 P b f₀ i j.succ := by
  intro hl
  have hj : j.val < (ps.map Prod.fst).length := by simp [hl]
  have he := congrArg (fun l : List (D → I) => l[j.val]?) hp
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (by simp),
    List.getElem_map,List.getElem_map,Option.some.injEq] at he
  rw [he]
  exact label662 hb _ _ (.inr (j,i))

theorem anchor675 (σ : L →+* V₀) (ps : Program I D L) (hp : ps.map Prod.fst = bs.map Link.e)
    (x : P.Assign b) (c : ℕ → D → V₀) (B : Matrix D D V₀) (r : D → V₀) (i : D) :
    diff331 U₀ ∣ line674 σ (coords675 P b hb) D₀ (live675 P b R x) c
      (final675 P b R x) ps e B r i -
      f₀ (bind290 (route290 P b) (signal250 R x i)) := by
  have hl : ps.length = bs.length := by simpa using congrArg List.length hp
  let z := coords675 (F:=F) P b hb
  let a := live675 P b R x
  let u := final675 P b R x
  let y := suffix674 σ z D₀ a c u ps
  have hz : z (e i) = edge333 P b f₀ i 0 := label662 hb _ _ (.inl i)
  have h₁ := base674 σ z D₀ a c u ps e B r i
  rw [hz] at h₁
  have h₂ := chain333 P b R f₀ x i (diff331 U₀) (fun j => y j.val i)
  have ht : y (Fin.last bs.length).val i = local333 P b R f₀ x i (Fin.last bs.length) :=
    congrFun (last674 σ z D₀ a c u ps hl) i
  have hs (j : Fin bs.length) : diff331 U₀ ∣ y j.castSucc.val i -
      (local333 P b R f₀ x i j.castSucc + edge333 P b f₀ i j.succ * y j.succ.val i) := by
    have h := step674 σ z D₀ a c u ps hl j i
    have hlb := labels675 (F:=F) P b hb ps hp j i
    dsimp only at hlb
    unfold z a at h
    rw [rev675,hlb] at h
    exact h
  have he := dvd_add h₁ (h₂ ht hs)
  change _ ∣ _ - edge333 P b f₀ i 0 * y 0 i + (edge333 P b f₀ i 0 * y 0 i - _) at he
  rw [sub_add_sub_cancel] at he
  exact he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coords675
#print axioms Erdos366.Skeleton.Neutral.live675
#print axioms Erdos366.Skeleton.Neutral.final675
#print axioms Erdos366.Skeleton.Neutral.rev675
#print axioms Erdos366.Skeleton.Neutral.labels675
#print axioms Erdos366.Skeleton.Neutral.anchor675
