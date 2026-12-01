import OddHighExponent.Certificate062

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk504 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 115 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 145 D) D)) (E (J 157 D) D)) D) D) (E (J 225 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 131 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 301 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P D D) (E (J 263 D) D)) (E (J 307 D) D)) D) D) (E (J 733 D) D)) D)) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 179 D) D)) (E (J 199 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P D D) (E (J 315 D) D)) (E (J 381 D) D)) D) D) (E (J 1377 D) D))) D)) D) (E (J 55 (P (P (P (P (P D D) D) (E (J 817 D) D)) (E (J 1481 D) D)) D)) D)) (E (J 59 (P (P (P D D) D) (E (J 8849 D) D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 429 D) D)) D)) D) D) (E (J 59 (P (P D D) (E (J 2281 D) D))) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) (E (J 113 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk504 : (State.search 77 96 31 5).Closed :=
  checkCertificate_sound cert_chunk504 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk505 : Certificate := (P (P (P (P (S (State.search 7 8 19 6) chunk496) (E (S (State.search 119 144 19 5) chunk501) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 49 D) D)) (E (J 57 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P D D) (E (J 93 D) D)) (E (J 115 D) D)) D) D)) D)) D))) D) (E (P (P (P (P (S (State.search 91 112 23 5) chunk503) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 97 D) D)) D) D) (E (J 129 D) D)) D) (E (J 173 D) D)) (E (J 213 D) D)) D) (E (J 479 D) D)) D)) (E (J 37 D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 545 D) D)) D)) (E (J 49 D) (E (J 49 D) D)))) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 111 D) D)) D)) D) D) (E (J 29 (P (P (P D D) D) (E (J 3921 D) D))) D)) D) (E (J 41 D) D)) (E (J 55 D) (E (J 69 D) D))) D) (E (P (P (P D (E (J 43 D) D)) (E (J 57 D) D)) D) D)))) (E (J 13 (P (P (P (P (P (P (P (P (S (State.search 77 96 31 5) chunk504) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 5877 D) D)) D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 107 D) D)) D) (E (J 151 D) D)) D) D) (E (J 671 D) D)) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 627 D) D)) (E (J 2073 D) D))) (E (J 43 D) D))) D) (E (J 61 (P (P (P D (E (J 969 D) D)) D) D)) (E (J 75 D) D))) (E (J 99 D) (E (J 147 D) (E (J 151 D) D)))) D)) (E (J 15 (P (P (P (P (P (P (P (P (P D D) (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 119 D) D)) (E (J 409 D) D))) (E (J 15 (P (P (P D D) (E (J 129 D) D)) (E (J 569 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk505 : (State.search 7 8 11 6).Closed :=
  checkCertificate_sound cert_chunk505 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk506 : Certificate := (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 33 (P (P D (E (J 635 D) D)) D)) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 49 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 91 D) D)) (E (J 113 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P D (E (J 97 D) D)) D) D) (E (J 199 D) D)) (E (J 351 D) D)) D)) D)) D) (E (J 35 (P (P D D) (E (J 749 D) D))) D)) (E (P D (E (J 39 D) D)) D))) D) (E (J 15 (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 253 D) D)) D) D) D)) (E (J 33 (P (P (P D D) (E (J 563 D) D)) D)) D)) D) D) (E (J 49 D) D)) D) (E (J 89 D) (E (J 117 D) D))) (E (J 191 D) (E (J 519 D) D)))) (E (J 17 (P (P D D) (E (J 179 D) D))) D))) (E (J 19 (P (P (P (P (P (P (P (P D D) D) (E (J 55 D) D)) (E (J 63 D) D)) D) D) (E (J 143 D) D)) D)) (E (J 23 D) (E (J 23 D) D)))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 27 D) D)) D) (E (J 37 D) D)) D)) D) (E (J 15 (P (P (P (P D (E (J 57 D) D)) D) (E (J 115 D) D)) (E (J 371 D) D))) D)) (E (J 19 (P (P (P D D) (E (J 227 D) D)) D)) (E (J 23 D) D))) D) (E (P (P (P D (E (J 15 D) D)) (E (J 19 D) D)) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk506 : (State.power 1 1 7 2 6).Closed :=
  checkCertificate_sound cert_chunk506 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk507 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 93 D) D)) D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 181 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 137 D) D)) D) D) D)) D) (E (P (P (P (P (P D (E (J 189 D) D)) D) D) (E (J 343 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P D D) (E (J 239 D) D)) D) D) (E (J 557 D) D)) D)) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 175 D) D)) D) D) (E (J 299 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 197 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P D D) (E (J 321 D) D)) D) D) (E (J 1335 D) D))) D)) (E (J 47 (P (P (P (P D D) (E (J 499 D) D)) D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 53 (P D D)) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk507 : (State.search 5 6 29 6).Closed :=
  checkCertificate_sound cert_chunk507 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk508 : Certificate := (P (P (P (P (P (S (State.search 5 6 29 6) chunk507) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 51 (P (P D D) (E (J 15187 D) D))) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 55 D) D)) D) (E (J 63 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) (E (J 81 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) D) D) (E (J 99 D) D)) D) (E (J 123 D) D)) (E (J 143 D) D)) D) (E (J 227 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 125 D) D)) D) (E (J 167 D) D)) (E (J 207 D) D)) D) (E (J 447 D) D)) D)) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 79 D) D)) D) D) (E (J 99 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) D) D) (E (J 157 D) D)) D) (E (J 225 D) D)) (E (J 301 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P D D) D) (E (J 275 D) D)) D) D) (E (J 789 D) D)) D)) D)) (E (J 49 (P (P (P (P D D) D) (E (J 677 D) D)) D)) D)) D) D) (E (J 85 D) (E (J 101 D) D))) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 111 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk508 : (State.search 5 6 19 6).Closed :=
  checkCertificate_sound cert_chunk508 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk509 : Certificate := (E (J 7 (P (P (P (P (P (S (State.search 5 6 19 6) chunk508) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 117 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 151 D) D)) D) D) (E (J 239 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 183 D) D)) D) D) (E (J 327 D) D)) D) (E (J 895 D) D)) D)) D) (E (J 45 (P (P (P (P (P (P D D) D) (E (J 351 D) D)) D) D) (E (J 2079 D) D))) D)) D) D) (E (J 59 D) D)) (E (J 69 D) D)) D) D) (E (J 175 D) (E (J 259 D) D))) D)) (E (J 21 (P (P (P (P D (E (J 89 D) D)) D) D) (E (J 419 D) D))) D))) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P D (E (J 79 D) D)) D) D) (E (J 97 D) D)) D) (E (J 119 D) D)) (E (J 139 D) D)) D) (E (J 217 D) D)) D) D)) (E (J 37 D) (E (J 37 D) D)))) (E (J 53 (P D D)) (E (J 91 D) (E (J 97 D) (E (J 97 D) D))))) D)) (E (J 13 (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 143 D) D)) D)) D) D) (E (J 31 (P (P D D) D)) D)) D) (E (J 45 D) (E (J 53 D) D))) (E (J 63 D) (E (J 81 D) D))) D)) (E (J 13 (P (P (P (P (P D (E (J 41 D) D)) D) (E (J 65 D) D)) (E (J 109 D) D)) D)) (E (J 13 (P (P D (E (J 129 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk509 : (State.power 1 1 5 1 6).Closed :=
  checkCertificate_sound cert_chunk509 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk510 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) D)) D) D)) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 29 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 35 D) D)) D) (E (J 53 D) D)) D)) D) D)) (E (P D (E (P D D) D)) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (J 21 (P (P (P D D) D) (E (J 317 D) D))) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 25 (P D D)) D)) D) (E (J 33 D) D)) (E (J 43 D) D)) D) (E (P D D) D))) (E (J 13 (P (P (P (P (P (P D D) (E (J 39 D) D)) D) (E (J 61 D) D)) (E (J 99 D) D)) D)) (E (J 15 (P D (E (J 409 D) D))) D))) D) (E (P (P (P (P D D) (E (J 15 (P D (E (J 191 D) D))) D)) (E (J 19 D) D)) D) (E (P D D) D)))) (E (J 7 (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 85 D) D)) D) D)) (E (J 19 (P (P (P D D) (E (J 175 D) D)) D)) D)) D) (E (J 31 D) (E (J 37 D) D))) (E (J 53 D) (E (J 91 D) D))) D)) (E (J 13 (P (P D (E (J 63 D) D)) D)) (E (J 13 D) (E (J 13 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk510 : (State.search 1 1 5 8).Closed :=
  checkCertificate_sound cert_chunk510 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible5 : Certificate := (P (P (P (P (P D (E (P D D) (E (P D D) (E (P (P D (E D (E (P D (E D (E D D))) (E (P D (E D D)) D)))) D) (E (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P D (E D D)) D) D)))))) (E (P (P (P D (E (P D (E (P D D) (E (P D D) (E (P D D) (E (P D D) D))))) (E (P D (E (P D D) (E (P D D) (E (P D D) D)))) (E (P D (E (P D D) (E (P D D) D))) (E (P D (E (P D D) D)) D))))) D) (S (State.power 11 12 13 1 3) chunk1)) (E (S (State.search 121 133 13 4) chunk3) (E (P (P (P D (E (P D (E (P (P D (E D (E (J 25 D) D))) D) (E (P (P D (E (J 25 D) D)) D) (E (P (P D (E (J 25 D) D)) D) D)))) (E (P (P D D) (E (P (P D (E (J 25 D) (E (J 27 D) D))) D) (E (P (P (P D D) (E (J 27 D) D)) D) D))) (E (P (P D D) (E (P (P D (E (J 25 D) D)) D) D)) D)))) D) (S (State.power 1331 1464 13 1 3) chunk4)) (S (State.power 1 1 11 4 4) chunk5))))) D) (E (P (S (State.search 7 8 11 4) chunk28) D) (S (State.power 1 1 7 2 4) chunk67))) (S (State.power 1 1 5 1 4) chunk203))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible5 : (State.search 1 1 5 5).Closed :=
  checkCertificate_sound cert_no_admissible5 _ (by decide +kernel)

end OddHighExponent
