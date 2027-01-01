import P18Source

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Erdos366.Layer Global366.Jet
variable {S ι κ : Type} [CommRing S] {m n : ℕ}

def upper {T : Type} (x : Fin (m+n) → T) : Fin m → T := fun i => x (Fin.castAdd n i)
def lower {T : Type} (x : Fin (m+n) → T) : Fin n → T := fun j => x (Fin.natAdd m j)

theorem halves {T : Type} (x : Fin (m+n) → T) : Fin.append (upper x) (lower x) = x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Fin.append_left .. 
  · exact Fin.append_right ..

theorem each {T : Type} {P : T → Prop} (x : Fin m → T) (y : Fin n → T)
    (hx : ∀ i, P (x i)) (hy : ∀ j, P (y j)) : ∀ k, P (Fin.append x y k) := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left]; exact hx i
  · rw [Fin.append_right]; exact hy i

def axes (S : Type) [CommRing S] (m n : ℕ) :
    Col S (m+n) ≃ₗ[S] Col S m × Col S n where
  toFun x := (upper x, lower x)
  invFun v := Fin.append v.1 v.2
  left_inv := halves
  right_inv v := Prod.ext (funext fun i => Fin.append_left v.1 v.2 i) (funext fun i => Fin.append_right v.1 v.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagonal (F : Col S m ≃ₗ[S] Col S m) (G : Col S n ≃ₗ[S] Col S n) :=
  (axes S m n).trans ((F.prodCongr G).trans (axes S m n).symm)

def triangle (a : ι → Fin m → S) (c : κ → Fin m → S) (b : κ → Fin n → S) :
    ι ⊕ κ → Fin (m+n) → S :=
  Sum.elim (fun i => Fin.append (a i) 0) (fun j => Fin.append (c j) (b j))

theorem dot (x u : Fin m → S) (y v : Fin n → S) :
    ∑ j, Fin.append x y j * Fin.append u v j =
    (∑ i, x i * u i) + ∑ j, y j * v j := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

end
end Erdos366.Split
