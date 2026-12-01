import OddValuation17.Certificate166

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1336 : Certificate := (P (P (P (P (P (P (P (S (State.search 725 930 71 4) chunk1330) D) (S (State.power 725 930 67 1 3) chunk1332)) D) D) (E (P (S (State.search 44225 57660 65 3) chunk1334) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 42775 55800 89 3) chunk1335) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 489 D) D)) D) D) D) D) D) D) (E (J 929 D) D)) D) (E (J 1327 D) D)) (E (J 1713 D) D)) D) (E (J 4465 D) D)) (E (J 29811 D) D))) D)) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 693 D) D)) D) D) D) D) D) D) (E (J 2115 D) D)) D) (E (J 6633 D) D))) D)) D) D) (E (J 119 (P (P (P (P (P (P (P D D) (E (J 1533 D) D)) D) (E (J 2419 D) D)) D) D) D)) D)) (E (J 125 (P (P (P (P (P D D) D) (E (J 3687 D) D)) D) (E (J 30663 D) D))) D)) D) (E (J 141 D) D)) D) D) (E (J 177 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1336 : (State.search 725 930 57 4).Closed :=
  checkCertificate_sound cert_chunk1336 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1337 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) (E (P (P (P (P (P (P D D) D) D) D) (E (J 491 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) D) D) D) (E (J 535 D) D)) D) (E (J 647 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 665 D) D)) D) (E (J 845 D) D)) (E (J 987 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 761 D) D)) D) (E (J 1007 D) D)) (E (J 1215 D) D)) D) (E (J 2161 D) D)) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 1099 D) D)) D) (E (J 1701 D) D)) (E (J 2391 D) D)) D) (E (J 17063 D) D))) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1337 : (State.search 38425 50220 91 3).Closed :=
  checkCertificate_sound cert_chunk1337 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1338 : Certificate := (P (P (P (P (P (S (State.search 725 930 57 4) chunk1336) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 38425 50220 91 3) chunk1337) (E (J 113 (P (P (P (P (P (P (P (P D D) (E (J 1041 D) D)) D) D) D) D) D) D)) D)) D) D) (E (J 123 (P (P (P (P (P D D) (E (J 2523 D) D)) D) (E (J 6343 D) D)) D)) D)) D) (E (J 133 (P D D)) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 193 D) D)) D) D) (E (J 267 D) D)) (E (J 313 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) D) D) D) D) D)) D) (E (J 117 (P (P (P (P D D) D) D) D)) D)) (E (J 119 (P (P (P (P D (E (J 2127 D) D)) D) D) D)) D)) D) (E (J 125 (P D (E (J 9037 D) D))) D)) (E (J 127 (P D D)) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 197 D) D)) D) D) (E (J 247 D) D)) (E (J 275 D) D)) D) (E (J 355 D) D)) D) D) (E (J 737 D) D)) (E (J 1235 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1338 : (State.search 725 930 47 4).Closed :=
  checkCertificate_sound cert_chunk1338 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1339 : Certificate := (P (P (P (S (State.search 725 930 47 4) chunk1338) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 321 D) D)) D) D) (E (J 481 D) D)) (E (J 589 D) D)) D) (E (J 1155 D) D)) D)) (E (J 65 D) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 231 D) D)) D) D) D) (E (J 293 D) D)) D) D) (E (J 383 D) D)) D) (E (J 501 D) D)) D) D) (E (J 1033 D) D)) (E (J 1707 D) D)) D)) (E (J 69 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1339 : (State.search 725 930 41 4).Closed :=
  checkCertificate_sound cert_chunk1339 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1340 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P (P D (E (J 837 D) D)) D) D)) D)) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 1041 D) D)) (E (J 1265 D) D)) D) D)) (E (P (P (P (P D (E (J 1299 D) D)) (E (J 1667 D) D)) D) (E (J 4159 D) D)) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 2481 D) D)) D)) D) (E (J 107 (P (P D D) (E (J 23045 D) D))) D)) (E (J 109 (P (P D (E (J 5719 D) D)) D)) D)) D) (E (J 115 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 145 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1340 : (State.search 575 744 79 4).Closed :=
  checkCertificate_sound cert_chunk1340 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1341 : Certificate := (P (P (P (P (P (P (S (State.search 575 744 79 4) chunk1340) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 225 D) D)) D) (E (J 259 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 245 D) D)) D) (E (J 289 D) D)) D) D) (E (J 411 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 309 D) D)) D) (E (J 381 D) D)) D) D) (E (J 627 D) D)) (E (J 825 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1341 : (State.search 575 744 67 4).Closed :=
  checkCertificate_sound cert_chunk1341 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1342 : Certificate := (P (P (P (P (P (P (P (S (State.search 575 744 67 4) chunk1341) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 201 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 243 D) D)) (E (J 255 D) D)) D) (E (J 285 D) D)) D) D) D) (E (J 387 D) D)) D) D) (E (J 563 D) D)) D) (E (J 851 D) D)) D) D) (E (J 6899 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 337 D) D)) D) D) D) (E (J 491 D) D)) D) D) (E (J 813 D) D)) D) (E (J 1599 D) D)) D)) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 397 D) D)) D) (E (J 455 D) D)) (E (J 495 D) D)) D) (E (J 601 D) D)) (E (J 681 D) D)) D) (E (J 939 D) D)) D) D) D) (E (J 6865 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1342 : (State.search 575 744 53 4).Closed :=
  checkCertificate_sound cert_chunk1342 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1343 : Certificate := (P (P (P (P (P (P (P (S (State.search 25 31 37 5) chunk1310) D) D) (E (P (P (S (State.search 775 992 37 4) chunk1326) D) D) (E (P (P (P (P (P (P (P D D) (E (J 57 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) D))) (E (P (P (P (P (P (S (State.search 725 930 41 4) chunk1339) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 239 D) D)) D) D) D) D) D) D) (E (J 311 D) D)) D) (E (J 347 D) D)) (E (J 369 D) D)) D) (E (J 427 D) D)) (E (J 463 D) D)) D) (E (J 571 D) D)) D) D) D) (E (J 1207 D) D)) D) D) (E (J 40467 D) D))) (E (J 87 D) D))) D) D) (E (J 143 D) (E (J 167 D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (J 171 D) D)) D))) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (S (State.search 575 744 53 4) chunk1342) D) D) (E (J 111 (P (P (P (P (P (P (P (P D (E (J 895 D) D)) D) D) D) D) D) D) (E (J 6799 D) D))) D)) D) (E (J 141 D) (E (J 153 D) D))) (E (J 167 D) (E (J 187 D) D))) D) (E (J 297 D) (E (J 379 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) D) (E (J 139 D) D)) D) (E (J 191 D) D)) (E (J 243 D) D)) D) (E (J 651 D) D)) D)) (E (J 35 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1343 : (State.search 25 31 23 5).Closed :=
  checkCertificate_sound cert_chunk1343 _ (by decide +kernel)

end OddValuation17
