import AP76Space
import AP76Choice

namespace Erdos366.Nested
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {I U J K V : Sector} {P Q : Plane} {d e H s Y S : ℝ} {r q : ℕ}
variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
  {A : Env X} {L : PriceModel} {b : Body L X} {x : X → ι → ℤ}

/-- The second cut takes the actual first retained vector as input. -/
def build (b : Body L X) (x : X → ι → ℤ) (r q : ℕ)
    (P Q : Plane) (d e H s : ℝ) : Body L (Space X ι r q) :=
  cut (cut b x r d P H s) keep q e Q H s

def pricePair (L : PriceModel) (U K J V : Sector) (ι : Type) [Fintype ι] [DecidableEq ι]
    (r q : ℕ) (d e s : ℝ) :=
  (seed L (Box ι r) (s*d)).cost (world U K (Box ι r)) +
  (seed L (Box ι q) (s*e)).cost (world J V (Box ι q))

omit [Nonempty X] in
theorem commute (c : Body L X) :
    build (b+c) x r q P Q d e H s = build b x r q P Q d e H s +
      (c.comap Prod.fst).comap Prod.fst := by
  unfold build
  rw [cut_add, cut_add]

omit [Nonempty X] in
theorem preserve {Z : Type} (g : X → Z) {p : Plane} (hg : Holds b (tap L p g)) :
    Holds (build b x r q P Q d e H s) (tap L p (fun w => g w.1.1)) := by
  have carry_over {D : Type} [Fintype D] {a : Body L D} {f : D → Z}
      (u : D → ι → ℤ) (l : ℕ) (R : Plane) (t : ℝ) (h : Holds a (tap L p f)) :
      Holds (cut a u l t R H s) (tap L p (fun w => f w.1)) := by
    have hc := h.comap (Prod.fst : D × Fresh ι l → D)
    rw [comap_tap] at hc
    exact (((hc.right _).right _).right _).right _
  exact carry_over keep q Q e (carry_over x r P d hg)

omit [Nonempty X] in
theorem typed_floors (hb : b.Sep) (tx : A.Typed I x) (hx : Holds b (tap L 0 x))
    (U K J V : Sector) (r q : ℕ) (P Q : Plane) (d e H s : ℝ) :
    let C := build b x r q P Q d e H s
    let Γ := scene A U K J V ι r q
    C.Sep ∧ Γ.Typed I (input x r q) ∧ Holds C (tap L 0 (input x r q)) ∧
      Γ.Typed U interim ∧ Holds C (tap L 0 interim) ∧
      Γ.Typed J output ∧ Holds C (tap L 0 output) := by
  obtain ⟨hs,ty,hy,_⟩ := cut_structure hb tx hx U K r d P H s
  obtain ⟨hc,tz,hz,hm,tm⟩ := cut_structure hs ty hy J V q e Q H s
  exact ⟨hc,input_type tx,preserve x hx,tm,hm,tz,hz⟩

end
end Erdos366.Nested
