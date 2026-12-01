import OddValuation17.Certificate114

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk920 : Certificate := (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 47 D) D)) D)) D) (E (P (P (P D (E (J 55 D) D)) (E (J 57 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 57 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 103 D) D)) (E (J 117 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 83 D) D)) D) (E (J 99 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 105 D) D)) D) (E (J 133 D) D)) (E (J 157 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 231 D) D)) D) (E (J 417 D) D)) (E (J 779 D) D)) D)) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk920 : (State.search 2401 2801 23 5).Closed :=
  checkCertificate_sound cert_chunk920 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk921 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 117 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (J 153 D) D)) D) D)) (E (P (P (P (P D D) (E (J 185 D) D)) D) (E (J 289 D) D)) D)) D) (E (J 41 (P (P (P (P (P D D) D) (E (J 353 D) D)) D) (E (J 1121 D) D))) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 229 D) D)) D) D)) (E (P (P (P (P D D) (E (J 307 D) D)) D) (E (J 763 D) D)) D)) D) (E (J 45 (P (P (P D D) D) (E (J 1483 D) D))) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) (E (J 123 D) D)) (E (J 169 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk921 : (State.search 45619 56020 23 4).Closed :=
  checkCertificate_sound cert_chunk921 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk922 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D (E (J 175 D) D)) D) D)) (E (P (P (P D (E (J 217 D) D)) D) (E (J 373 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 45 (P (P D D) (E (J 1559 D) D))) D)) (E (J 47 (P (P D D) D)) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 49 (P D D)) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 91 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 101 D) D)) D) (E (J 137 D) D)) D) D) (E (J 469 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk922 : (State.search 40817 50418 23 4).Closed :=
  checkCertificate_sound cert_chunk922 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk923 : Certificate := (P (P (P (P (P (S (State.search 2401 2801 23 5) chunk920) D) (E (P (S (State.search 45619 56020 23 4) chunk921) D) (E (P D D) D))) (E (P (P (S (State.search 40817 50418 23 4) chunk922) D) (E (J 39 (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) (E (J 243 D) D)) D) (E (J 463 D) D)) (E (J 959 D) D))) (E (J 43 D) D))) (E (P (P D D) (E (J 45 D) D)) D))) D) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 69 D) D)) D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P D (E (J 83 D) D)) D) (E (J 101 D) D)) (E (J 113 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P D D) (E (J 149 D) D)) D) (E (J 209 D) D)) (E (J 273 D) D)) D) (E (J 937 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 219 D) D)) D) (E (J 385 D) D)) (E (J 673 D) D)) D)) D)) D) D) (E (J 57 D) D)) D) (E (J 121 D) (E (J 179 D) D))) (E (J 429 D) D))) (E (J 17 (P (P (P (P D D) (E (J 85 D) D)) D) (E (J 367 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk923 : (State.search 2401 2801 13 5).Closed :=
  checkCertificate_sound cert_chunk923 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk924 : Certificate := (E (P (P (S (State.search 2401 2801 13 5) chunk923) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 393 D) D)) D) D)) (E (J 43 (P (P (P D D) (E (J 699 D) D)) D)) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) (E (J 77 D) D)) D) D) (E (J 247 D) D)) D)) (E (J 25 (P D D)) (E (J 25 D) D)))) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (P (P (P D (E (J 171 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 29 D) D)) D) (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 121 D) D)) (E (J 439 D) D))) (E (J 17 D) D))) (E (J 19 (P (P (P (P (P D (E (J 77 D) D)) D) D) (E (J 251 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P (P D D) (E (J 15 (P D (E (J 439 D) D))) D)) (E (J 19 D) D)) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk924 : (State.power 1 1 7 4 5).Closed :=
  checkCertificate_sound cert_chunk924 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk925 : Certificate := (E (P (P (S (State.search 7 8 13 5) chunk683) (E (J 13 (P (P (S (State.search 77 96 19 4) chunk750) (E (J 99 (P (P (P (P (P (P (S (State.search 1309 1728 113 3) chunk760) D) (E (J 1177 D) D)) (E (J 1473 D) D)) D) (E (J 3133 D) D)) (E (J 7775 D) D))) (E (J 147 D) (E (J 151 D) (E (J 151 D) D))))) D)) (E (J 15 (P (S (State.search 847 1064 19 4) chunk785) (E (J 409 D) D))) (E (J 15 (P (P (P (P (P (P (S (State.search 9317 11712 29 4) chunk787) D) D) (E (J 59 (P (P (P (P (P (P (P (P D D) (E (J 363 D) D)) (E (J 421 D) D)) D) (E (J 651 D) D)) D) D) (E (J 11275 D) D))) (E (J 67 D) D))) D) (E (J 129 D) (E (J 199 D) D))) (E (J 569 D) D))) (E (J 15 (P (P (P (P (P (P (P (P (P D D) (E (J 35 (P D (E (J 2325 D) D))) D)) (E (J 39 D) D)) D) D) (E (J 59 D) D)) D) (E (J 131 D) D)) (E (J 591 D) D))) (E (J 15 (P (P D (E (J 131 D) D)) (E (J 593 D) D))) D)))))) D) (E (P (P (P (P (P (S (State.search 49 57 19 5) chunk806) (E (S (State.search 833 1026 19 4) chunk823) (E (P (P (S (State.search 14161 17499 23 4) chunk827) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 163 D) D)) D) D) (E (J 269 D) D)) D) (E (J 571 D) D)) (E (J 1563 D) D))) (E (J 43 D) D))) (E (P (P (P (P (P D D) D) (E (J 29 (P D (E (J 653 D) D))) D)) D) (E (J 39 D) D)) D)))) D) (S (State.power 49 57 13 1 4) chunk856)) (S (State.power 49 57 11 1 4) chunk890)) D) (E (P (P (S (State.search 343 400 13 5) chunk916) (S (State.power 343 400 11 1 4) chunk919)) D) (S (State.power 1 1 7 4 5) chunk924))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk925 : (State.power 1 1 7 1 5).Closed :=
  checkCertificate_sound cert_chunk925 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk926 : Certificate := (E (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E D (E (J 61 D) D))) D) D) (E (J 67 D) (E (J 69 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P D (E (J 65 D) (E (J 65 D) D))) (E (J 67 D) (E (J 69 D) D))) D) D) (E (J 77 D) (E (J 79 D) D))) D) D) (E (J 95 D) (E (J 99 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 99 D) D)) D) D))) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 99 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk926 : (State.power 185 228 41 1 3).Closed :=
  checkCertificate_sound cert_chunk926 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk927 : Certificate := (E (P (P (P (P (P D (E (P D D) (E (P (P D D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 63 D) (E (J 63 D) D))) D) D) (E (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) D)) D) D))) (S (State.power 185 228 41 1 3) chunk926)) D) (E (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk927 : (State.power 5 6 37 1 4).Closed :=
  checkCertificate_sound cert_chunk927 _ (by decide +kernel)

end OddValuation17
