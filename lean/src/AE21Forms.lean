import AE21Shear
import AE21Retract

namespace Erdos366.Primary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
open Erdos366.Diagonal
variable {E : Type} [Field E] [NumberField E] {m r : ℕ}
    (x : Fin m → Fin r) (a : Fin m → Fin r → 𝓞 E) (n : ℕ)
local notation "T" => (Fin r → ModO E n)

variable [NeZero n] {δ ε : Type} (b t : Plane)

theorem shear_forms (f g : δ → Fin r → 𝓞 E) (w : δ → Plane) (l : List δ)
    (he : ∀ i ∈ l, ∀ z, row (dvd_refl n) (f i) (shear x a n z) = row (dvd_refl n) (g i) z) :
    (forms S I b (dvd_refl n) f w l).pull b (fun _ => shear x a n) =
      forms S I b (dvd_refl n) g w l := by
  unfold forms known
  induction l with
  | nil => rw [List.foldr_nil,List.foldr_nil,Probe.pull_tap]
  | cons i l ih =>
    have h : (row (dvd_refl n) (f i)).comp (shear x a n) = row (dvd_refl n) (g i) :=
      AddMonoidHom.ext (he i List.mem_cons_self)
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup,ih (fun j hj => he j (List.mem_cons_of_mem _ hj)),
      compose,h]

theorem shear_graph (hx : Function.Injective x) (ha : ∀ i, Outer x (a i))
    (l : List (Fin m)) (f : ε → Fin r → 𝓞 E) (w : ε → Plane) (k : List ε)
    (hf : ∀ i ∈ k, Outer x (f i)) :
    (graph S I b t (dvd_refl n) (difference x a) l f w k).pull b (fun _ => shear x a n) =
      graph S I b t (dvd_refl n) (axis E x) l f w k := by
  unfold graph
  rw [Probe.pull_sup,shear_forms x a n b _ (axis E x) _ _
    (fun i _ => difference_fixed x a n hx ha i),
    shear_forms x a n b f f w k (fun i hi => outer_fixed x a n (f i) (hf i hi))]

end
end Erdos366.Primary
