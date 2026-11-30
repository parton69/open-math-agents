import OddValuation17.Certificate189

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1520 : Certificate := (P (P (P (P (P (P (S (State.search 145 180 43 5) chunk1517) (E (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 131 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 299 D) D)) D) D)) D)) D) (E (P (S (State.search 5365 6840 41 4) chunk1518) D) D)) D) D) (E (P (P (P (P (S (State.search 4495 5760 41 4) chunk1519) D) (E (J 75 (P (P D (E (J 2157 D) D)) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1520 : (State.search 145 180 31 5).Closed :=
  checkCertificate_sound cert_chunk1520 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1521 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 89 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 93 D) D)) D) D) D)) (E (P (P (P (P D (E (J 97 D) D)) D) D) (E (J 113 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) D) (E (J 145 D) D)) (E (J 159 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) (E (J 157 D) D)) D) D) (E (J 205 D) D)) (E (J 231 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P D (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) (E (J 399 D) D)) (E (J 511 D) D)) D) D) (E (J 15185 D) D))) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1521 : (State.search 115 144 43 5).Closed :=
  checkCertificate_sound cert_chunk1521 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1522 : Certificate := (P (P (P (S (State.search 115 144 43 5) chunk1521) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 129 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 265 D) D)) (E (J 311 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P D (E (J 245 D) D)) (E (J 271 D) D)) D) (E (J 351 D) D)) D) D) (E (J 719 D) D)) (E (J 1185 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P (P D D) (E (J 473 D) D)) (E (J 577 D) D)) D) (E (J 1111 D) D)) D)) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 185 D) D)) D) (E (J 221 D) D)) D) D) (E (J 325 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P D (E (J 259 D) D)) (E (J 287 D) D)) D) (E (J 379 D) D)) D) D) (E (J 845 D) D)) (E (J 1577 D) D)) D)) D)) D) D) (E (J 65 (P (P (P (P (P D D) (E (J 677 D) D)) (E (J 913 D) D)) D) (E (J 3783 D) D))) D)) D) (E (J 75 (P D D)) D)) (E (J 81 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1522 : (State.search 115 144 37 5).Closed :=
  checkCertificate_sound cert_chunk1522 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1523 : Certificate := (P (P (P (P (S (State.search 115 144 37 5) chunk1522) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 443 D) D)) D) D)) D) D) (E (J 67 (P (P (P D (E (J 841 D) D)) (E (J 1241 D) D)) D)) D)) (E (J 69 (P (P (P D D) (E (J 1563 D) D)) (E (J 3861 D) D))) D)) D) D) (E (J 79 D) D)) D) D) (E (J 99 D) D)) D) (E (J 123 D) D)) (E (J 143 D) D)) D) (E (J 227 D) D)) D) D) (E (P D D) D))) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 763 D) D)) D)) D) (E (J 69 (P (P D (E (J 2087 D) D)) (E (J 10199 D) D))) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 97 D) D)) D) D) (E (J 125 D) D)) D) (E (J 167 D) D)) (E (J 207 D) D)) D) (E (J 447 D) D)) D)) (E (J 35 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1523 : (State.search 115 144 29 5).Closed :=
  checkCertificate_sound cert_chunk1523 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1524 : Certificate := (P (P (P (P (P (P (P (S (State.search 5 6 37 6) chunk1514) D) D) (E (P (P (P (P (P (S (State.search 155 192 43 5) chunk1515) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 613 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 67 (P D D)) D)) (E (J 69 (P D (E (J 34745 D) D))) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 127 D) D)) D) D) (E (J 181 D) D)) D) D)) D)) D) (E (P (S (State.search 5735 7296 41 4) chunk1516) D) D)) D) D) D)) (E (S (State.search 145 180 31 5) chunk1520) D)) D) D) (E (P (P (S (State.search 115 144 29 5) chunk1523) D) D) (E (P (P (P (P (P D D) (E (J 33 (P D D)) D)) (E (J 35 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1524 : (State.search 5 6 23 6).Closed :=
  checkCertificate_sound cert_chunk1524 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1525 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 231 D) D)) D) D) D)) (E (P (P (P (P D (E (J 265 D) D)) D) D) (E (J 431 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 515 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P D (E (J 449 D) D)) D) (E (J 717 D) D)) D) D)) D)) D) D) (E (J 69 (P (P D (E (J 1395 D) D)) (E (J 2979 D) D))) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 65 (P (P (P D (E (J 1201 D) D)) D) (E (J 475253 D) D))) D)) (E (J 69 (P D (E (J 3515 D) D))) D)) D) D) (E (J 79 D) D)) D) D) (E (J 99 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1525 : (State.search 95 120 43 5).Closed :=
  checkCertificate_sound cert_chunk1525 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1526 : Certificate := (P (P (P (P (P (P (P (S (State.search 95 120 43 5) chunk1525) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 855 D) D)) D) D)) D) D) (E (J 71 (P D (E (J 9659 D) D))) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) (E (J 157 D) D)) D) (E (J 225 D) D)) (E (J 301 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 789 D) D)) D)) (E (J 45 D) D))) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) (E (J 161 D) D)) D) (E (J 185 D) D)) D) D) (E (J 255 D) D)) (E (J 297 D) D)) D) D) (E (J 677 D) D)) D)) (E (J 51 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1526 : (State.search 95 120 29 5).Closed :=
  checkCertificate_sound cert_chunk1526 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1527 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 65 (P D (E (J 3129 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) D) (E (J 151 D) D)) D) D) (E (J 239 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 327 D) D)) D) (E (J 895 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1527 : (State.search 85 108 41 5).Closed :=
  checkCertificate_sound cert_chunk1527 _ (by decide +kernel)

end OddValuation17
