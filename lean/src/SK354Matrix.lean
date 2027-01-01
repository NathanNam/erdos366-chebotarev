import SK354Read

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1500000
variable (x y c z : E) (g : Aut E) (U : S → S → Prop)
  (w : S → S → ℕ) (L : P → Coord n S → E) (τ : E →ₐ[ℚ] ℂ)

def at354 (x y c z : E) (L : P → Coord n S → E) (t : Test354 E n P S) :
    Matrix (Id354 t) (Id354 t) ℂ :=
  Matrix.of fun i j => t.τ (readAt x y c z t.g j.val (L (t.e i).val))

def dec354 (D : Type) : DecidableEq D := inferInstance

omit [IsGalois ℚ E] in
theorem map354 {D I V : Type} [Fintype D] [AddCommGroup V] [Module E V]
    (a : I → V) (e : D ≃ I) (r : D → V →ₗ[E] E) (v : DecidableEq D) (σ : E →ₐ[ℚ] ℂ) :
    @Matrix.det D v _ ℂ _ (Matrix.of fun i j => σ (r j (a (e i)))) = σ (genericDet a e r) := by
  have he : v = dec354 D := Subsingleton.elim _ _
  subst v
  exact (σ.map_det (minor a e r)).symm

omit [IsGalois ℚ E] [Fintype P] in
theorem det354 (t : Test354 E n P S) (v : DecidableEq (Id354 t)) :
    @Matrix.det (Id354 t) v _ ℂ _ (at354 x y c z L t) = t.τ (rawDet L x y c z t.g t.q t.o t.b t.e) := by
  exact map354 (D:=Id354 t) (atLevel t.q L t.b) t.e
    (fun j => readAt x y c z t.g j.val) v t.τ

def options354 (U : S → S → Prop) (L : P → Coord n S → E)
    (t : Test354 E n P S) (j : Id354 t) (b : S) (i : Id354 t) : ℂ :=
  (col354 t j).elim 0 fun a => if U a b then t.τ (L (t.e i).val (.inr b)) else 0

omit [IsGalois ℚ E] [Fintype P] in
theorem reference354 (t : Test354 E n P S) (r : S → S)
    (j : Id354 t) (b : S) (hb : col354 t j = some b) (i : Id354 t) :
    options354 U L t j (r b) i = at354 x y c z (first354 U r ∘ L) t i j := by
  rcases j with ⟨(k|k),hj⟩
  · cases hb
  · have e : k = b := Option.some.inj hb
    subst b
    simp only [options354,col354,block,Sum.elim_inr,Option.elim,at354,Matrix.of_apply,
      Function.comp_apply,scalar354,first354]
    split <;> simp

omit [IsGalois ℚ E] [Fintype P] in
theorem mixRead354 (t : Test354 E n P S) (r : S → S) :
    row351 (col354 t) (at354 x y c z (first354 U r ∘ L) t) (options354 U L t)
      (fun b i => (w b i : ℂ)) = at354 x y c z (mix354 U w ∘ L) t := by
  ext i j
  rcases j with ⟨(k|k),hj⟩
  · simp only [row351,col354,block,Sum.elim_inl,Option.elim,at354,Matrix.of_apply,
      Function.comp_apply,firstRead354,sym354]
  · simp only [row351,col354,block,Sum.elim_inr,Option.elim,at354,Matrix.of_apply,
      Function.comp_apply,scalar354,mix354,map_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [options354,col354,block,Sum.elim_inr,Option.elim,map_mul,map_natCast]
    split <;> simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.at354
#print axioms Erdos366.Skeleton.Neutral.dec354
#print axioms Erdos366.Skeleton.Neutral.map354
#print axioms Erdos366.Skeleton.Neutral.det354
#print axioms Erdos366.Skeleton.Neutral.options354
#print axioms Erdos366.Skeleton.Neutral.reference354
#print axioms Erdos366.Skeleton.Neutral.mixRead354
