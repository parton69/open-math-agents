import OddValuation17.Certificate099

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk800 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 231 (P D (E D D))) D)) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 275 D) D)) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 387 D) D)) D) D) (E (J 425 D) D)) D) D) (E (J 477 D) D)) (E (J 497 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 701 D) D)) D) D) (E (J 915 D) D)) D) (E (J 1171 D) D)) D) D) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk800 : (State.search 620977 820800 115 2).Closed :=
  checkCertificate_sound cert_chunk800 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk801 : Certificate := (E (P (P (P (S (State.search 21413 27360 31 3) chunk799) (E (J 113 (S (State.search 620977 820800 115 2) chunk800)) (E (J 131 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 129 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P D (E (J 203 D) D)) D) D) (E (J 287 D) D)) (E (J 341 D) D)) D) D) (E (J 959 D) D)) D)) D)) D) (E (J 55 (P (P (P (P (P (P (P D D) (E (J 335 D) D)) D) D) (E (J 649 D) D)) (E (J 1007 D) D)) D)) D)) (E (J 59 (P (P (P (P (P (P D (E (J 369 D) D)) D) (E (J 533 D) D)) D) D) (E (J 2325 D) D))) D)) D) (E (J 69 (P (P D (E (J 1943 D) D)) (E (J 7475 D) D))) D)) D) D) (E (J 109 D) D)) (E (J 143 D) D)) D) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk801 : (State.power 931 1140 23 1 3).Closed :=
  checkCertificate_sound cert_chunk801 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk802 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 147 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) (E (J 271 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 327 D) D)) D) (E (J 889 D) D)) (E (J 65803 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk802 : (State.search 548359 694944 37 3).Closed :=
  checkCertificate_sound cert_chunk802 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk803 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 63 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 143 D) D)) D) D) (E (J 217 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 287 D) D)) D) (E (J 649 D) D)) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 1103 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk803 : (State.search 512981 651510 37 3).Closed :=
  checkCertificate_sound cert_chunk803 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk804 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 61 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 63 (P D D)) D)) (E (J 67 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 93 D) D)) D) (E (J 113 D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 548359 694944 37 3) chunk802) D) D) D)) (E (P (P (P (S (State.search 512981 651510 37 3) chunk803) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 305 D) D)) (E (J 345 D) D)) D) (E (J 483 D) D)) D) D) (E (J 1615 D) D)) (E (J 13825 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk804 : (State.search 17689 21717 29 4).Closed :=
  checkCertificate_sound cert_chunk804 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk805 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 119 D) D)) D) D) (E (J 145 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) D) D) (E (J 199 D) D)) (E (J 223 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P D (E (J 203 D) D)) D) (E (J 243 D) D)) D) D) (E (J 375 D) D)) (E (J 473 D) D)) D) D) (E (J 4453 D) D))) D)) D) (E (J 57 (P (P (P (P (P (P (P (P D (E (J 295 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) (E (J 1389 D) D)) (E (J 5765 D) D))) D)) (E (J 61 (P (P (P (P (P (P (P D D) (E (J 441 D) D)) (E (J 529 D) D)) D) (E (J 945 D) D)) D) D)) D)) D) (E (J 73 (P (P D D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk805 : (State.search 406847 521208 37 3).Closed :=
  checkCertificate_sound cert_chunk805 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk806 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 47 D) (E (J 47 (P D D)) D))) (E (J 49 D) (E (J 51 D) D))) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 51 D) D)) D) D))) D) D) (E (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) D)) D) D) D))) (E (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) D)) D) D) D)) D))) D) D) (E (P (P (S (State.search 1127 1368 29 4) chunk790) D) D) (E (P (P (S (State.search 25921 31521 29 4) chunk791) D) D) D))) D) (E (P (P (P (P (S (State.search 931 1140 29 4) chunk796) D) D) (S (State.power 931 1140 23 1 3) chunk801)) D) (E (P (P (P (P (S (State.search 17689 21717 29 4) chunk804) D) D) (E (P (P (P (P (P (P (S (State.search 406847 521208 37 3) chunk805) D) D) (E (J 121 D) D)) (E (J 163 D) D)) D) D) (E (J 25 (P D D)) D))) D) (E (P (P (P D D) (E (P (P (P D (E (J 167 D) D)) D) D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk806 : (State.search 49 57 19 5).Closed :=
  checkCertificate_sound cert_chunk806 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk807 : Certificate := (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) (E (J 123 D) D))) D) (E (P (P (P D D) (E (J 123 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) (E (J 141 D) D))) D) (E (J 181 D) (E (J 199 D) D))) (E (P (P (P (P (P D D) D) (E (J 145 D) D)) D) (E (J 201 D) D)) D))) D) (E (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 127 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 109 D) D)) D) D) (E (J 147 D) D)) D) (E (J 207 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk807 : (State.power 833 1026 37 1 3).Closed :=
  checkCertificate_sound cert_chunk807 _ (by decide +kernel)

end OddValuation17
