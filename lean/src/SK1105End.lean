import SK1104End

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


open Gauss
set_option maxHeartbeats 850000
variable {K B X J ν : Type} [Field K] [Field B]
    (T : Trial K J X) (ι : J → ν)

theorem int1105 {f : MvPolynomial J K} (hf : f ∈ intPoly J K) :
    MvPolynomial.rename ι f ∈ intPoly ν K := by
  obtain ⟨g,rfl⟩ := hf
  exact ⟨MvPolynomial.rename ι g, MvPolynomial.map_rename _ _ _⟩

def embed1105 : Trial K ν X where
  env := T.env
  tap := T.tap
  S := T.S
  idx := T.idx
  site := T.site
  coeff i k x := MvPolynomial.rename ι (T.coeff i k x)
  sep := T.sep
  unit i := by
    obtain ⟨k,hk⟩ := T.unit i
    exact ⟨k,fun x => by rw [hk,map_one]⟩
  integral i k x := int1105 ι (T.integral i k x)

variable [Finite ν] (Q : Arena K B) (p : PriceAt B)

theorem sameLeg1105 {w u : ν → ℝ} (h : ∀ i, w (ι i) = u (ι i)) (i : T.S) :
    (embed1105 T ι).leg Q p w i = (embed1105 T ι).leg Q p u i := by
  have he : Q.x w ∘ ι = Q.x u ∘ ι := by
    funext j
    simp only [Function.comp_apply,Arena.x,h j]
  apply ((embed1105 T ι).gen_leg Q p w i).unique
  have hu := (embed1105 T ι).gen_leg Q p u i
  change ((embed1105 T ι).leg Q p u i).Gen
    (fun k x => Q.eval w (MvPolynomial.rename ι (T.coeff i k x)))
  change ((embed1105 T ι).leg Q p u i).Gen
    (fun k x => Q.eval u (MvPolynomial.rename ι (T.coeff i k x))) at hu
  simp only [Arena.eval,MvPolynomial.eval₂Hom_rename,he] at hu ⊢
  exact hu

theorem sameBody1105 [Finite X] {w u : ν → ℝ} (h : ∀ i, w (ι i) = u (ι i)) :
    (embed1105 T ι).body Q p w = (embed1105 T ι).body Q p u := by
  rw [Trial.body,Trial.body]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (fun L : Leg p.lab X => L.atSite (T.site i)) (sameLeg1105 T ι Q p h i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.int1105
#print axioms Erdos366.Skeleton.Neutral.embed1105
#print axioms Erdos366.Skeleton.Neutral.sameLeg1105
#print axioms Erdos366.Skeleton.Neutral.sameBody1105
