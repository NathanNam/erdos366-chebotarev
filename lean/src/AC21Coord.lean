import AC21Length

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

def coord (α : Type) (f : D →+ X) : (α → D) →+ (α → X) where
  toFun x j := f (x j)
  map_zero' := funext fun _ => f.map_zero
  map_add' x y := funext fun j => f.map_add (x j) (y j)

omit [Finite D] [Finite X] in
theorem coord_inj (α : Type) (hf : Function.Injective f) :
    Function.Injective (coord α f) := fun _ _ he => funext fun j => hf (congrFun he j)

omit [Finite X] [Finite Y] in
theorem coord_onto (α : Type) (hr : Function.Surjective r) :
    Function.Surjective (coord α r) := by
  intro y
  choose x hx using fun j => hr (y j)
  exact ⟨x,funext hx⟩

variable {f r}

omit [Finite D] [Finite X] [Finite Y] in
theorem coord_seq (α : Type) (h : Sequence f r) :
    Sequence (coord α f) (coord α r) where
  injective := coord_inj f α h.injective
  onto := coord_onto r α h.onto
  lift y hy := by
    choose x hx using fun j => h.lift (y j) (congrFun hy j)
    exact ⟨x,funext hx⟩
  zero x := funext fun j => h.zero (x j)

omit [Finite D] [Finite X] [Finite Y] in
theorem coord_square (α : Type) {Z : Type} [AddCommGroup Z]
    (g : D →+ Z) (k : Z →+ Y) (he : ∀ x, r (f x) = k (g x)) (x : α → D) :
    coord α r (coord α f x) = coord α k (coord α g x) := funext fun j => he (x j)

end
end Erdos366.Prefix
