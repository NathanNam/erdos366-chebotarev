import SK430End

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


open Gauss PowerPrice Finset WindowPrice
variable {K X J F L B : Type} [Field K] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    [CommRing L] [Field B] (φ : MvPolynomial (Var (P.Assign b) P.Term) F →+* L)
    (ψ : L →+* B) (v : AbsoluteValue B ℝ) {q : ℝ}
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000


def partner431 : Fin 2 → Fin 2 := ![1,0]

def shared431 (V : P.Assign b → Data382 L N) (x₀ : P.Assign b) : Prop :=
  ∀ x, (V x).c = (V x₀).c ∧ (V x).C = (V x₀).C ∧ (V x).r = (V x₀).r ∧
       (V x).s = (V x₀).s ∧ (V x).t = (V x₀).t

def local431 (V : P.Assign b → Data382 L N) : Prop :=
  (∀ j x y, slot430 P b 1 j x = slot430 P b 1 j y → (V x).B j = (V y).B j) ∧
  (∀ j x y, slot430 P b 0 j x = slot430 P b 0 j y → (V x).H j = (V y).H j)

theorem together431 (hv : IsNonarchimedean v) (n : ℕ) (D : L)
    (V : P.Assign b → Data382 L N) (x₀ : P.Assign b)
    (hs : shared431 P b V x₀) (hl : local431 P b V)
    (d : Fin 2 → B) (hd : ∀ i, d i ≠ 0) (hi : ∀ i, v (d i)⁻¹ ≤ q)
    (hz : ∀ i j, v (z430 P b φ ψ i j) = 1)
    (hq : 1 ≤ q)
    (ha : ∀ j, v (ψ ((V x₀).c j)) ≤ q ∧ v (ψ ((V x₀).C j)) ≤ q ∧
      v (ψ ((V x₀).t j)) ≤ q ∧ v (ψ (↑((V x₀).t j)⁻¹:L)) ≤ q)
    (hb : ∀ j, v (ψ ((V x₀).r j)) ≤ q ∧ v (ψ (↑((V x₀).r j)⁻¹:L)) ≤ q ∧
      v (ψ ((V x₀).s j)) ≤ q ∧ v (ψ (↑((V x₀).s j)⁻¹:L)) ≤ q)
    (hc : ∀ j x, v (ψ ((V x).B j)) ≤ q ∧ v (ψ ((V x).H j)) ≤ q)
    (he : ∀ i j, ψ (edge333 P b φ i j) ≠ 0 ∧
      max 1 (v (ψ D))*v (ψ (edge333 P b φ i j))*q^11 < 1) :
    ∃ (u : Fin N → L) (U : Fin 2 → Fin N → 𝓞 K → Seed b → B),
      (∀ j, v (ψ (u j)) = 1) ∧ ∀ i,
      (∀ x, ψ (line382 (pair382 P b R φ n D x (V x)) i) =
        R.signal (ψ.comp (φ.comp MvPolynomial.C)) (path430 P b φ ψ u) i x +
        ∑ j, path430 P b φ ψ u i (j.succ,some (P.core i)) * d i *
          U i j (slot430 P b (partner431 i) j x).1 (slot430 P b (partner431 i) j x).2) ∧
      ∀ j x, v (U i j (slot430 P b (partner431 i) j x).1
        (slot430 P b (partner431 i) j x).2) < 1 := by
  let a := V x₀
  let e := edge333 P b φ
  let u := common408 n D a.c a.C (e 0) (e 1) a.r a.s a.t
  let g := scalar408 n D a.c a.C (e 0) (e 1) a.r a.s a.t
  have hm := pair408 P b R φ n D V x₀ (fun x => (hs x).1) (fun x => (hs x).2.1)
    (fun x => (hs x).2.2.1) (fun x => (hs x).2.2.2.1) (fun x => (hs x).2.2.2.2)
  obtain ⟨h,k,l⟩ := paired414 v ψ D (e 0) a.r a.t hv n a.c a.C (e 1) a.s hq
    (fun j => (ha j).1) (fun j => (ha j).2.1)
    (fun j => (hb j).1) (fun j => (hb j).2.1)
    (fun j => (hb j).2.2.1) (fun j => (hb j).2.2.2)
    (fun j => (ha j).2.2.1) (fun j => (ha j).2.2.2) (he 0) (he 1)
  let Y := fun x => pair382 P b R φ n D x (V x)
  obtain ⟨U,hU⟩ := local430 P b R φ ψ v 0 1 a.r a.t u g (d 0) (fun x => (Y x).u)
    (fun x => (V x).B) (fun x => (hm x).1) (fun j x y h => congrArg ψ (hl.1 j x y h))
    (fun j x => (hc j x).1) (hz 0) (hd 0) (hi 0) k
  obtain ⟨W,hW⟩ := local430 P b R φ ψ v 1 0 a.s a.t u g (d 1) (fun x => (Y x).v)
    (fun x => (V x).H) (fun x => (hm x).2) (fun j x y h => congrArg ψ (hl.2 j x y h))
    (fun j x => (hc j x).2) (hz 1) (hd 1) (hi 1) l
  refine ⟨u,![U,W],h,?_⟩
  intro i
  fin_cases i
  · exact hU
  · exact hW

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.partner431
#print axioms Erdos366.Skeleton.Neutral.shared431
#print axioms Erdos366.Skeleton.Neutral.local431
#print axioms Erdos366.Skeleton.Neutral.together431
