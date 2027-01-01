import AE21List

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

variable [NeZero n] {δ : Type} (b : Plane)
  (f : δ → Fin r → 𝓞 E) (w : δ → Plane) (l : List δ)

theorem product_taps (M : Matrix (Fin r) (Fin r) (𝓞 E)) (h : Fin r → Plane) (t : Plane)
    (s : List (Fin m)) (hs : Lists x f w l M h t s) :
    (Probe.pi (fun j => (Probe.tap (h j) : Probe S I (fun _ => ModO E n)))).pull b
       (fun _ => flagO E n M) =
      graph S I b t (dvd_refl n) (axis E x) s f w l := by
  have equ (W : World S) (z : W.Val (fun _ => T)) :
      W.Has ((Probe.pi (fun j => (Probe.tap (h j) : Probe S I (fun _ => ModO E n)))).pull b
        (fun _ => flagO E n M)) z ↔ W.Has (graph S I b t (dvd_refl n) (axis E x) s f w l) z := by
    unfold graph
    rw [World.has_pull,World.has_pi,vector_iff x n f w l M h t s hs,World.has_sup,
      has_forms,has_forms]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  exact le_antisymm (Probe.le_iff.mpr fun W z => (equ W z).mpr)
    (Probe.le_iff.mpr fun W z => (equ W z).mp)

end
end Erdos366.Primary
