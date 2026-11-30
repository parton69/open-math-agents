import OddValuation17.Certificate171

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1376 : Certificate := (P (P (P (S (State.search 78793 100800 47 3) chunk1375) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) (E (J 471 D) D)) (E (J 635 D) D)) D) D)) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 273 D) D)) (E (J 303 D) D)) D) (E (J 407 D) D)) D) D) (E (J 989 D) D)) (E (J 2159 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1376 : (State.search 78793 100800 41 3).Closed :=
  checkCertificate_sound cert_chunk1376 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1377 : Certificate := (P (P (P (P (P (S (State.search 78793 100800 41 3) chunk1376) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 141 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 225 D) D)) D) D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 471 D) D)) D) D) (E (J 913 D) D)) (E (J 1401 D) D)) D)) (E (J 69 D) D))) D) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 407 D) D)) (E (J 425 D) D)) D) D) (E (J 495 D) D)) D) (E (J 563 D) D)) D) D) D) D) D) D) (E (J 1237 D) D)) D) (E (J 2055 D) D)) (E (J 3157 D) D)) D)) (E (J 115 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1377 : (State.search 78793 100800 31 3).Closed :=
  checkCertificate_sound cert_chunk1377 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1378 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 123 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 153 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1378 : (State.search 62491 80640 69 3).Closed :=
  checkCertificate_sound cert_chunk1378 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1379 : Certificate := (P (P (P (P (S (State.search 62491 80640 69 3) chunk1378) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 149 D) D)) D) D) (E (J 169 D) D)) D) (E (J 187 D) D)) D) D) (E (J 233 D) D)) (E (J 255 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 257 D) D)) D) D) (E (J 351 D) D)) (E (J 405 D) D)) D) (E (J 611 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1379 : (State.search 62491 80640 61 3).Closed :=
  checkCertificate_sound cert_chunk1379 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1380 : Certificate := (P (P (P (P (S (State.search 62491 80640 61 3) chunk1379) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 211 D) D)) D) D) (E (J 255 D) D)) D) (E (J 301 D) D)) D) D) (E (J 435 D) D)) (E (J 521 D) D)) D) (E (J 919 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) D) (E (J 161 D) D)) D) D) D) D) D) D) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) (E (J 239 D) D)) D) (E (J 265 D) D)) D) D) D) (E (J 351 D) D)) D) D) (E (J 489 D) D)) D) (E (J 695 D) D)) D) D) (E (J 2427 D) D)) (E (J 31799 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1380 : (State.search 62491 80640 53 3).Closed :=
  checkCertificate_sound cert_chunk1380 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1381 : Certificate := (P (P (P (P (P (P (S (State.search 62491 80640 53 3) chunk1380) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 247 D) D)) D) (E (J 261 D) D)) D) D) D) D) D) D) (E (J 351 D) D)) D) (E (J 395 D) D)) (E (J 425 D) D)) D) (E (J 501 D) D)) (E (J 553 D) D)) D) (E (J 713 D) D)) D) D) D) (E (J 2069 D) D)) D)) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 391 D) D)) (E (J 409 D) D)) D) D) (E (J 473 D) D)) D) (E (J 533 D) D)) D) D) D) D) D) D) (E (J 1099 D) D)) D) (E (J 1701 D) D)) (E (J 2393 D) D)) D) (E (J 17125 D) D))) D)) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 693 D) D)) (E (J 747 D) D)) D) D) (E (J 991 D) D)) D) (E (J 1299 D) D)) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1381 : (State.search 62491 80640 41 3).Closed :=
  checkCertificate_sound cert_chunk1381 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1382 : Certificate := (E (P (P (P (P (P (P (P (P (P (S (State.search 2717 3360 39 4) chunk1371) (E (P (S (State.search 100529 127680 41 3) chunk1372) D) D)) D) D) (E (P (P (S (State.search 84227 107520 37 3) chunk1374) D) D) (E (P (P (P (P D D) (E (J 61 D) D)) D) D) D))) (E (S (State.search 78793 100800 31 3) chunk1377) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (S (State.search 62491 80640 41 3) chunk1381) D) (E (J 165 D) (E (J 187 D) D))) D) D) (E (J 1039 D) D))) (E (J 31 (P (P (P (P (P (P (P D D) (E (J 125 D) D)) (E (J 145 D) D)) D) (E (J 235 D) D)) D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) (E (J 67 D) D)) D) (E (J 81 D) D)) D) D) (E (J 141 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 165 D) D)) D) (E (J 291 D) D)) D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1382 : (State.power 143 168 19 1 4).Closed :=
  checkCertificate_sound cert_chunk1382 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1383 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1383 : (State.search 2431 3024 43 4).Closed :=
  checkCertificate_sound cert_chunk1383 _ (by decide +kernel)

end OddValuation17
