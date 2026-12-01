import OddValuation17.Certificate081

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk656 : Certificate := (P (P (P (P (P (P (P (S (State.search 26299 34384 103 3) chunk655) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 383 D) D)) (E (J 401 D) D)) D) D) (E (J 461 D) D)) D) (E (J 519 D) D)) D) D) D) D) D) D) (E (J 1043 D) D)) D) (E (J 1569 D) D)) (E (J 2141 D) D)) D) (E (J 9307 D) D)) D)) D) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 455 D) D)) (E (J 477 D) D)) D) D) (E (J 567 D) D)) D) (E (J 657 D) D)) D) D) D) D) D) D) (E (J 1803 D) D)) D) (E (J 4297 D) D)) (E (J 15933 D) D))) D)) D) D) D) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 781 D) D)) (E (J 851 D) D)) D) D) (E (J 1185 D) D)) D) (E (J 1651 D) D)) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk656 : (State.search 26299 34384 89 3).Closed :=
  checkCertificate_sound cert_chunk656 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk657 : Certificate := (P (P (P (S (State.search 91 112 23 4) chunk629) D) (E (J 33 (P (P (P (S (State.search 1729 2240 41 3) chunk639) D) (E (J 479 (P (P (P (P (P (P (P D D) (E (J 21465 D) D)) D) (E (J 33455 D) D)) D) D) D)) (E (J 729 D) (E (J 739 D) D)))) D)) (S (State.power 91 112 19 2 3) chunk644))) (E (J 43 (P (P (P (P (S (State.search 1547 2016 53 3) chunk654) D) D) (E (J 545 D) (E (J 719 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 26299 34384 89 3) chunk656) D) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P D (E (J 957 D) D)) (E (J 1045 D) D)) D) D) D) D) (E (J 2097 D) D)) (E (J 2683 D) D)) D) D) (E (J 24471 D) D))) D)) D) (E (J 141 (P (P (P (P (P (P D D) (E (J 2261 D) D)) (E (J 2825 D) D)) D) D) D)) D)) D) D) (E (J 165 D) D)) (E (J 175 D) D)) D) (E (J 207 D) D)) D) D) (E (J 297 D) D)) (E (J 353 D) D)) D) D) (E (J 1075 D) D)) D)) (E (J 49 (P (P (P (P (P (P D (E (J 315 D) D)) (E (J 379 D) D)) D) D) (E (J 1353 D) D)) D)) (E (J 49 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk657 : (State.search 91 112 17 4).Closed :=
  checkCertificate_sound cert_chunk657 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk658 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 61 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) D)) (E (J 67 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) (E (J 155 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk658 : (State.search 1183 1464 41 4).Closed :=
  checkCertificate_sound cert_chunk658 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk659 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 67 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 (P D D)) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) (E (J 259 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 363 D) D)) D) (E (J 1237 D) (E (J 3577 D) D))) (E (P (P D D) (E (J 4397 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk659 : (State.search 43771 55632 41 3).Closed :=
  checkCertificate_sound cert_chunk659 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk660 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) (E (J 325 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk660 : (State.search 36673 46848 47 3).Closed :=
  checkCertificate_sound cert_chunk660 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk661 : Certificate := (P (P (P (S (State.search 36673 46848 47 3) chunk660) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 199 D) D)) D) D) (E (J 281 D) D)) (E (J 331 D) D)) D) D) (E (J 883 D) D)) D)) (E (J 51 D) D))) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 147 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 255 D) D)) D) D) (E (J 407 D) D)) (E (J 523 D) D)) D) D) (E (J 40213 D) D))) (E (J 53 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk661 : (State.search 36673 46848 41 3).Closed :=
  checkCertificate_sound cert_chunk661 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk662 : Certificate := (P (P (P (P (P (S (State.search 1183 1464 41 4) chunk658) D) (E (P (S (State.search 43771 55632 41 3) chunk659) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 491 D) D)) D) (E (J 10315 D) D)) D)) D) D))) D) D) (E (P (P (P (P (S (State.search 36673 46848 41 3) chunk661) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 279 D) D)) D) D) (E (J 393 D) D)) (E (J 463 D) D)) D) (E (J 751 D) D)) D) D)) (E (J 63 D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk662 : (State.search 1183 1464 31 4).Closed :=
  checkCertificate_sound cert_chunk662 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk663 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 77 D) D)) D)) D) (E (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 131 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk663 : (State.search 34307 43920 53 3).Closed :=
  checkCertificate_sound cert_chunk663 _ (by decide +kernel)

end OddValuation17
