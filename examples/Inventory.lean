import Zempic

/- A checkout service owns the transaction. This pure function decides how
many units to grant from the snapshot inside it. Zero means no reservation.
The caller must commit the update atomically or retry with fresh stock. -/
def grant (stock requested : Nat) : Nat :=
  if requested ≤ stock then requested else 0

theorem grant_safe (stock requested : Nat) :
    grant stock requested ≤ stock := by
  unfold grant
  split <;> omega

theorem grant_complete (stock requested : Nat) :
    grant stock requested = requested ↔ requested ≤ stock := by
  unfold grant
  split <;> omega

/-- The second request sees the remaining stock after the first. -/
def twoOrders (stock first second : Nat) : Nat :=
  let sold := grant stock first
  sold + grant (stock - sold) second

theorem twoOrders_safe (stock first second : Nat) :
    twoOrders stock first second ≤ stock := by
  have h₁ := grant_safe stock first
  have h₂ := grant_safe (stock - grant stock first) second
  simp only [twoOrders]
  omega

#zempic grant twoOrders to "build/Inventory.hs"
