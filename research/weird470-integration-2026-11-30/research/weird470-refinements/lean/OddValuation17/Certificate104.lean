import OddValuation17.Certificate103

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk832 : Certificate := (P (P (P (S (State.search 637 798 47 4) chunk828) D) (E (P (P (P (P (S (State.search 27391 35112 53 3) chunk829) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 231 D) D)) D) (E (J 287 D) D)) D) D) (E (J 489 D) D)) (E (J 669 D) D)) D) D)) (E (J 55 D) D))) D) (E (P (P D (E (J 55 D) D)) D) D))) (E (P (P (S (State.search 26117 33516 47 3) chunk831) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 245 D) D)) D) D) (E (J 305 D) D)) D) (E (J 373 D) D)) D) D) (E (J 605 D) D)) (E (J 787 D) D)) D) (E (J 2267 D) D))) (E (J 67 D) D))) (E (P (P (P (P D D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk832 : (State.search 637 798 41 4).Closed :=
  checkCertificate_sound cert_chunk832 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk833 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk833 : (State.search 23569 30324 61 3).Closed :=
  checkCertificate_sound cert_chunk833 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk834 : Certificate := (P (P (P (P (S (State.search 23569 30324 61 3) chunk833) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 189 D) D)) (E (J 205 D) D)) D) (E (J 247 D) D)) D) D) (E (J 383 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 295 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) (E (J 1385 D) D)) (E (J 5693 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk834 : (State.search 23569 30324 53 3).Closed :=
  checkCertificate_sound cert_chunk834 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk835 : Certificate := (P (P (P (P (P (S (State.search 23569 30324 53 3) chunk834) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 289 D) D)) D) D) (E (J 377 D) D)) D) (E (J 489 D) D)) D) D) (E (J 983 D) D)) (E (J 1573 D) D)) D)) (E (J 69 D) D))) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 163 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) (E (J 197 D) D)) D) (E (J 207 D) D)) D) D) D) D) D) D) (E (J 257 D) D)) D) (E (J 281 D) D)) (E (J 295 D) D)) D) (E (J 331 D) D)) (E (J 353 D) D)) D) (E (J 411 D) D)) D) D) D) (E (J 661 D) D)) D) D) (E (J 1409 D) D)) D) (E (J 9381 D) D))) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk835 : (State.search 23569 30324 43 3).Closed :=
  checkCertificate_sound cert_chunk835 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk836 : Certificate := (P (P (P (P (S (State.search 637 798 41 4) chunk832) D) (E (P (P (S (State.search 23569 30324 43 3) chunk835) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) (E (J 251 D) D)) D) (E (J 267 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 409 D) D)) (E (J 439 D) D)) D) (E (J 521 D) D)) (E (J 579 D) D)) D) (E (J 757 D) D)) D) D) D) (E (J 2475 D) D)) D)) (E (J 89 D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk836 : (State.search 637 798 33 4).Closed :=
  checkCertificate_sound cert_chunk836 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk837 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D (E (J 103 (P D D)) D)) D) (E (J 109 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 165 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk837 : (State.search 19747 25536 73 3).Closed :=
  checkCertificate_sound cert_chunk837 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk838 : Certificate := (P (P (P (S (State.search 19747 25536 73 3) chunk837) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) D) D) D) (E (J 183 D) D)) D) D) (E (J 215 D) D)) D) (E (J 247 D) D)) D) D) (E (J 333 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) (E (J 263 D) D)) D) (E (J 311 D) D)) D) D) (E (J 459 D) D)) (E (J 557 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk838 : (State.search 19747 25536 67 3).Closed :=
  checkCertificate_sound cert_chunk838 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk839 : Certificate := (P (P (P (P (S (State.search 19747 25536 67 3) chunk838) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 191 D) D)) (E (J 199 D) D)) D) (E (J 213 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 315 D) D)) D) D) (E (J 423 D) D)) D) (E (J 569 D) D)) D) D) (E (J 1373 D) D)) (E (J 2875 D) D))) D)) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 161 D) D)) D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 241 D) D)) (E (J 253 D) D)) D) (E (J 283 D) D)) D) D) D) (E (J 383 D) D)) D) D) (E (J 551 D) D)) D) (E (J 827 D) D)) D) D) (E (J 5503 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk839 : (State.search 19747 25536 59 3).Closed :=
  checkCertificate_sound cert_chunk839 _ (by decide +kernel)

end OddValuation17
