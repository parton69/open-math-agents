import OddValuation17.Certificate102

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk824 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 61 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 79 D) D)) (E (J 81 D) D)) D) D) (E (J 97 D) D)) D) D) (E (J 127 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 129 D) D)) D) D) (E (J 187 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) D) (E (J 151 D) D)) D) D) (E (J 237 D) D)) D) (E (J 439 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk824 : (State.search 14161 17499 37 4).Closed :=
  checkCertificate_sound cert_chunk824 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk825 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 89 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 219 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) (E (J 153 D) D)) D) D) (E (J 199 D) D)) (E (J 223 D) D)) D) D) (E (J 385 D) D)) D) D) (E (J 4193 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) (E (J 161 D) D)) D) (E (J 185 D) D)) D) D) (E (J 255 D) D)) (E (J 295 D) D)) D) D) (E (J 669 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk825 : (State.search 438991 559968 41 3).Closed :=
  checkCertificate_sound cert_chunk825 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk826 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 95 D) D)) D) D) (E (J 109 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) (E (J 159 D) D)) D) D) (E (J 207 D) D)) (E (J 233 D) D)) D) D) (E (J 419 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) (E (J 193 D) D)) D) (E (J 231 D) D)) D) D) (E (J 347 D) D)) (E (J 429 D) D)) D) D) (E (J 2237 D) D))) D)) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 225 D) D)) (E (J 247 D) D)) D) (E (J 311 D) D)) D) D) (E (J 565 D) D)) (E (J 817 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk826 : (State.search 410669 524970 41 3).Closed :=
  checkCertificate_sound cert_chunk826 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk827 : Certificate := (P (P (P (P (P (P (P (S (State.search 14161 17499 37 4) chunk824) D) D) (E (P (P (P (P (S (State.search 438991 559968 41 3) chunk825) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P D D) (E (J 249 D) D)) (E (J 275 D) D)) D) (E (J 357 D) D)) D) D) (E (J 739 D) D)) (E (J 1241 D) D)) D)) D)) D) D) D)) (E (P (P (P (P (P (S (State.search 410669 524970 41 3) chunk826) D) (E (J 63 (P (P (P (P (P (P (P D D) D) (E (J 539 D) D)) (E (J 677 D) D)) D) (E (J 1549 D) D)) D)) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 309 D) D)) D) (E (J 417 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 373 D) D)) D) (E (J 541 D) D)) D) D) (E (J 2483 D) D)) D)) D) D) (E (J 67 (P (P (P (P D D) (E (J 853 D) D)) (E (J 1263 D) D)) D)) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) (E (J 145 D) D)) D) D) (E (J 579 D) D))) (E (J 31 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk827 : (State.search 14161 17499 23 4).Closed :=
  checkCertificate_sound cert_chunk827 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk828 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 157 D) D)) (E (J 173 D) D)) D) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk828 : (State.search 637 798 47 4).Closed :=
  checkCertificate_sound cert_chunk828 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk829 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk829 : (State.search 27391 35112 53 3).Closed :=
  checkCertificate_sound cert_chunk829 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk830 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 133 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk830 : (State.search 26117 33516 59 3).Closed :=
  checkCertificate_sound cert_chunk830 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk831 : Certificate := (P (P (P (P (P (P (S (State.search 26117 33516 59 3) chunk830) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 165 D) D)) D) D) (E (J 191 D) D)) D) (E (J 217 D) D)) D) D) (E (J 279 D) D)) (E (J 311 D) D)) D) (E (J 421 D) D)) D) D) (E (J 1073 D) D)) (E (J 2597 D) D))) (E (J 59 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk831 : (State.search 26117 33516 47 3).Closed :=
  checkCertificate_sound cert_chunk831 _ (by decide +kernel)

end OddValuation17
