import X19Action
import A64Tensor

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage
open Erdos366.FrameCost Erdos366.Drop Filter Erdos366.Action Erdos366.Columns
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
attribute [local instance] Erdos366.Columns.library_profiles

variable {E : Type} [Field E] [NumberField E]

theorem tensor_matrix {p : Nat.Primes} (α : (prism p).R E) :
    flatten (integral p E 1) (integral p E 1) (α • LinearMap.id) =
      Matrix.of (fun i j : Fin 1 × Over.Ix E =>
        Over.proj i.2 (wrap E (prism p).A α * Over.r (Over.basis E j.2))) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  generalize (Pi.single k 1 : Fin 1 × Over.Ix E → (prism p).A) = w
  obtain ⟨v,rfl⟩ := (integral p E 1).surjective w
  funext ⟨i,r⟩
  rw [flatten_apply]
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change Over.proj r (wrap E (prism p).A α * wrap E (prism p).A (v 0)) = ∑ j : Fin 1 × Over.Ix E,
    Over.proj r (wrap E (prism p).A α * Over.r (Over.basis E j.2)) * Over.proj j.2 (wrap E (prism p).A (v j.1))
  rw [Fintype.sum_prod_type,Fintype.sum_unique,Over.proj_mul_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (n d : ℕ)

theorem tensor_rep (α : (prism v.resPrime).R E) (r j : Over.Ix E) :
    ∀ᶠ i in Z.U, (chooseRep (ordinary Z n d)).rep
        (Over.proj r (wrap E (prism v.resPrime).A α * Over.r (Over.basis E j))) i =
      Over.proj r ((action Z E n d).rep α i * Over.r (Over.basis E j)) := by
  let φ := ordinary Z n d
  let c := Over.basis E j
  obtain ⟨y,hy,hp⟩ := coord_eval φ E (wrap E (prism v.resPrime).A α * Over.r c)
  have ha : GermRing.mk Z.U.toFilter ((action Z E n d).rep α) = extend φ E (wrap E (prism v.resPrime).A α) :=
    represents ((extend φ E).comp (wrap E (prism v.resPrime).A).toRingHom) α
  have he : ∀ᶠ i in Z.U, y i = (action Z E n d).rep α i * Over.r c := by
    apply GermRing.eq.mp
    rw [hy,map_mul,extend_right,← ha,← map_mul]
    rfl
  have hs : ∀ᶠ i in Z.U, (chooseRep φ).rep (Over.proj r (wrap E (prism v.resPrime).A α * Over.r c)) i =
      Over.proj r (y i) :=
    GermRing.eq.mp ((represents φ _).trans (hp r).symm)
  filter_upwards [hs,he] with i hi h
  exact hi.trans (congrArg (Over.proj r) h)

theorem tensor_action (α : (prism v.resPrime).R E) :
    ∀ᶠ i in Z.U, ∀ z : tensorRing E (T Z n) i,
      actM (chooseRep (ordinary Z n d))
        (flatten (integral v.resPrime E 1) (integral v.resPrime E 1)
          (α • LinearMap.id)) i (fun j => Over.proj j.2 z) =
        fun j => Over.proj j.2 ((action Z E n d).act α i z) := by
  rw [tensor_matrix]
  filter_upwards [eventually_all.mpr (fun r => eventually_all.mpr
    (tensor_rep Z n d α r))] with i hi z
  funext ⟨j,r⟩
  change (∑ k : Fin 1 × Over.Ix E,
    (chooseRep (ordinary Z n d)).rep (Over.proj r (wrap E (prism v.resPrime).A α * Over.r (Over.basis E k.2))) i *
      Over.proj k.2 z) = Over.proj r ((action Z E n d).rep α i * z)
  rw [Fintype.sum_prod_type,Fintype.sum_unique,Over.proj_mul_left]
  exact Finset.sum_congr rfl fun k _ => by rw [hi r k,mul_comm]

end
end Erdos366.Diagonal
