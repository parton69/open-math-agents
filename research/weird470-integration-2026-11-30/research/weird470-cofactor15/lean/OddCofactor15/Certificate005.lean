import OddCofactor15.Certificate004
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk40 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 53 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 89 D) D)) D)) D) D) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) (E (J 131 D) D)) D) D) (E (J 403 D) (E (J 679 D) D))) (E (J 3043 D) D))) (E (J 29 (P (P (P D D) D) (E (J 1489 D) D))) D))) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) (E (J 225 D) D)) D) (E (J 399 D) D)) (E (J 715 D) D)) D)) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk40 : (State.search 5831 7200 19 3).Closed :=
  checkCertificate_sound cert_chunk40 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk41 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 141 D) D)) D) (E (J 195 D) D)) (E (J 249 D) D)) D) (E (J 703 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) (E (J 339 D) D)) (E (J 543 D) D)) D)) (E (J 39 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk41 : (State.search 4459 5600 29 3).Closed :=
  checkCertificate_sound cert_chunk41 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk42 : Certificate := (E (J 15 (P (P (P (P (P (P (S (State.search 4459 5600 29 3) chunk41) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 271 D) D)) (E (J 303 D) D)) D) (E (J 405 D) D)) D) D) (E (J 979 D) D)) (E (J 2113 D) D))) (E (J 63 D) D))) D) (E (J 115 (P (P (P D D) D) D)) (E (J 167 D) D))) (E (J 371 D) D))) (E (J 17 (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 277 D) D)) D) D)) D) D) (E (J 43 D) D)) (E (J 47 D) D)) D) D) (E (J 83 D) D)) D) (E (J 325 D) D))) (E (J 17 (P D (E (J 377 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk42 : (State.power 343 400 13 1 3).Closed :=
  checkCertificate_sound cert_chunk42 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk43 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 139 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 345 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 559 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk43 : (State.search 3773 4800 41 3).Closed :=
  checkCertificate_sound cert_chunk43 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk44 : Certificate := (P (P (P (P (P (P (S (State.search 3773 4800 41 3) chunk43) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 159 D) D)) D) (E (J 183 D) D)) D) D) (E (J 249 D) D)) (E (J 289 D) D)) D) D) (E (J 633 D) D)) D) D)) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 383 D) D)) D) D) (E (J 631 D) D)) (E (J 831 D) D)) D) (E (J 2681 D) D))) (E (J 69 D) D))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 537 D) D)) D) D) (E (J 943 D) D)) D) (E (J 2191 D) D)) D)) (E (J 83 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk44 : (State.search 3773 4800 29 3).Closed :=
  checkCertificate_sound cert_chunk44 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk45 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 39 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 125 D) D)) (E (J 171 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 101 D) D)) D) (E (J 139 D) D)) D) D) (E (J 471 D) D))) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P D D) D) (E (J 155 D) D)) D) D) (E (J 245 D) D)) D) (E (J 465 D) D)) (E (J 959 D) D))) D)) (E (P D (E (J 45 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk45 : (State.search 2401 2801 17 4).Closed :=
  checkCertificate_sound cert_chunk45 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk46 : Certificate := (P (P (S (State.search 2401 2801 17 4) chunk45) D) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 65 D) D)) D) D)) (E (P (P (P D (E (J 69 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 85 D) D)) D) (E (J 101 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 149 D) D)) D) (E (J 211 D) D)) (E (J 275 D) D)) D) (E (J 937 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) D) D) (E (J 221 D) D)) D) (E (J 385 D) D)) (E (J 673 D) D)) D)) D)) D) D) (E (J 57 (P D (E (J 8601 D) D))) D)) D) (E (J 121 D) (E (J 179 D) D))) (E (J 429 D) D))) (E (J 17 (P (P D D) (E (J 367 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk46 : (State.search 2401 2801 13 4).Closed :=
  checkCertificate_sound cert_chunk46 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk47 : Certificate := (E (P (P (S (State.search 2401 2801 13 4) chunk46) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 393 D) D)) D) D)) (E (J 43 (P (P (P (P D D) D) (E (J 699 D) D)) D)) D)) D) (E (J 49 (P (P D (E (J 819 D) D)) D)) D)) D) D) (E (J 65 D) D)) (E (J 77 D) D)) D) D) (E (J 247 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P (P D D) (E (J 29 D) D)) D) (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P (P (P D D) (E (J 57 D) D)) D) (E (J 121 D) D)) (E (J 439 D) D))) D)) (E (J 19 (P (P (P (P D D) D) (E (J 251 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P D (E (J 15 D) D)) (E (J 19 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk47 : (State.power 1 1 7 4 4).Closed :=
  checkCertificate_sound cert_chunk47 _ (by decide +kernel)

end OddCofactor15
