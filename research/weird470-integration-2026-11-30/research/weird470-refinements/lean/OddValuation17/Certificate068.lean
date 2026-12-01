import OddValuation17.Certificate067

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk544 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) (E (J 87 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 111 D) D)) (E (J 127 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 259 D) D)) (E (J 363 D) D)) D) (E (J 5633 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk544 : (State.search 454597 571634 31 3).Closed :=
  checkCertificate_sound cert_chunk544 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk545 : Certificate := (E (P (P (S (State.search 26741 33516 23 3) chunk543) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 197 D) D)) (E (J 199 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) (E (J 225 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 251 D) D)) (E (J 257 D) D)) D) D) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) (E (J 337 D) D)) D) (E (J 367 D) D)) D) D) D) D) D) D) (E (J 569 D) D)) D) (E (J 699 D) D)) (E (J 793 D) D)) D) (E (J 1109 D) D)) (E (J 1405 D) D)) D) (E (J 3253 D) D)) D)) (E (J 125 D) (E (J 127 D) D)))) (E (P (P (P (P (P (P (S (State.search 454597 571634 31 3) chunk544) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 275 D) D)) D) (E (J 587 D) D)) (E (J 1679 D) D))) D)) D) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 205 D) D)) D) D) (E (J 245 D) D)) D) (E (J 289 D) D)) D) D) (E (J 411 D) D)) (E (J 487 D) D)) D) (E (J 819 D) D)) D) D)) (E (J 69 D) D))) D) (E (J 135 D) (E (J 213 D) D))) (E (P (P (P (P (P (P D (E (J 39 D) D)) D) D) (E (J 61 D) D)) D) (E (J 139 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk545 : (State.power 1573 1862 17 1 3).Closed :=
  checkCertificate_sound cert_chunk545 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk546 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 57 (P D (E D D))) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 105 D) D)) D) (E (J 133 D) D)) (E (J 155 D) D)) D) (E (J 261 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 137 D) D)) D) (E (J 187 D) D)) (E (J 235 D) D)) D) (E (J 597 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk546 : (State.search 388531 486780 29 3).Closed :=
  checkCertificate_sound cert_chunk546 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk547 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 95 D) D)) D) D) (E (J 187 D) D)) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (S (State.search 388531 486780 29 3) chunk546) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 175 D) D)) D) (E (J 205 D) D)) D) D) (E (J 291 D) D)) (E (J 347 D) D)) D) D) (E (J 1009 D) D)) D)) (E (J 55 D) D))) D) (E (P (P (P (P (P D (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk547 : (State.search 20449 24339 19 4).Closed :=
  checkCertificate_sound cert_chunk547 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk548 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 115 D) D)) D) (E (J 149 D) D)) (E (J 177 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 279 D) D)) D) (E (J 609 D) D)) (E (J 1881 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk548 : (State.search 347633 438102 31 3).Closed :=
  checkCertificate_sound cert_chunk548 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk549 : Certificate := (E (P (P (S (State.search 20449 24339 19 4) chunk547) (E (P (P (P (P (P (P (S (State.search 347633 438102 31 3) chunk548) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) (E (J 161 D) D)) (E (J 175 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 703 D) D)) D)) D)) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 281 D) D)) D) D) D) (E (J 377 D) D)) D) D) (E (J 543 D) D)) D) (E (J 807 D) D)) D) D) (E (J 4709 D) D))) (E (J 81 D) D))) D) (E (J 195 D) (E (J 405 D) D))) (E (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 51 D) D)) D) D) (E (J 93 D) D)) D) (E (J 547 D) D)) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 203 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (J 35 D) D)) D) D) (E (J 51 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) (E (J 73 D) D)) D) (E (J 213 D) D)) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk549 : (State.power 121 133 13 2 4).Closed :=
  checkCertificate_sound cert_chunk549 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk550 : Certificate := (E (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (J 37 D) D)) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 39 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 55 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) (E (J 103 D) D)) (E (J 133 D) D)) D) D) (E (P (P (P (P D (E (J 127 D) D)) (E (J 175 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (J 25 (P (P (P (P D D) (E (J 141 D) D)) (E (J 203 D) D)) D)) D)) D) D))) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (J 25 (P (P (P (P D D) (E (J 155 D) D)) (E (J 233 D) D)) D)) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk550 : (State.power 1331 1464 17 1 4).Closed :=
  checkCertificate_sound cert_chunk550 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk551 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) (E (J 115 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 99 D) D)) (E (J 111 D) D)) D) (E (J 155 D) D)) D) D) (E (J 719 D) D)) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 291 D) D)) D) (E (J 671 D) D)) (E (J 2619 D) D))) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk551 : (State.search 328757 409920 23 3).Closed :=
  checkCertificate_sound cert_chunk551 _ (by decide +kernel)

end OddValuation17
